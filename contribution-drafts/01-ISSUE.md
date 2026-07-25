# DRAFT ISSUE — for runtimeverification/kernel-rust-verification-spike
# NOT SENT. For Warren's review.
# Suggested title: Discharging the `core.mem.size_of` axiom, with the per-type sizes pinned (patch ready)

---

Your README lists this first under "Next":

> Discharge the opaque `size_of` axiom (model `core.mem.size_of` as a concrete
> constant) so `parse_one_no_panic` depends only on the standard Lean axioms.

Done, and the "concrete constant" part works better than I first thought. Branch:
https://github.com/repowazdogz-droid/kernel-rust-verification-spike/tree/spike-typeclass

Happy to open a PR against `main` if you want it.

## Result

Baseline at `851cade9`, Lean 4.31.0, Aeneas `c2015b86`:

```
'NoPanicRemodel.parse_one_no_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 spike_binder_remodel.core.mem.size_of]
```

After:

```
'NoPanicRemodel.parse_one_no_panic' depends on axioms: [propext, Classical.choice, Quot.sound]
'NoPanicRemodel.parse_one_no_panic_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'NoPanicRemodel.size_of_binder_buffer_object' depends on axioms: [propext, Classical.choice, Quot.sound]
'NoPanicRemodel.type_to_size_ptr' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake build` completes successfully, 1702 jobs.

## The change

```lean
class RustSized (T : Type) where
  size : Std.Usize

@[rust_fun "core::mem::size_of"]
def core.mem.size_of (T : Type) [inst : RustSized T] : Result Std.Usize :=
  ok inst.size

instance : RustSized uapi.flat_binder_object     := ⟨24#usize⟩
instance : RustSized uapi.binder_fd_object       := ⟨24#usize⟩
instance : RustSized uapi.binder_buffer_object   := ⟨40#usize⟩
instance : RustSized uapi.binder_fd_array_object := ⟨32#usize⟩
instance : RustSized Std.Usize                   := ⟨8#usize⟩
```

`@[rust_fun]` accepts the instance argument, and your generated call sites
(`core.mem.size_of uapi.flat_binder_object` inside `type_to_size`) elaborate
unchanged by instance synthesis. I did not have to touch a single call site.

## What this buys beyond removing the axiom

`type_to_size` now computes, so the sizes are provable rather than assumed:

```lean
theorem size_of_binder_buffer_object :
    core.mem.size_of uapi.binder_buffer_object = ok 40#usize := rfl

theorem type_to_size_ptr :
    type_to_size BINDER_TYPE_PTR = ok (some 40#usize) := by
  unfold type_to_size BINDER_TYPE_PTR; rfl
```

These are on the branch as a layout regression gate, not as documentation. If
someone edits an instance to a wrong value they fail to compile. I checked by
setting `binder_buffer_object` to `99#usize`:

```
error: Not a definitional equality: the left-hand side
  core.mem.size_of uapi.binder_buffer_object
is not definitionally equal to the right-hand side
  ok 40#usize
```

The proofs also get shorter, since every arm computes:

```lean
theorem type_to_size_no_panic (type_ : Std.U32) :
    ∃ r, type_to_size type_ = ok r := by
  unfold type_to_size
  split <;> exact ⟨_, rfl⟩
```

One more thing falls out. `ptr_align`'s size-related obstruction is now
discharged: `∃ n, core.mem.size_of Std.Usize = ok n ∧ 1 ≤ n.val` is provable
against the `Std.Usize` instance. The `sorry` at `NoPanic.lean:88` stays, because
its `Try`-trait obstruction is untouched, but one of the three you listed is gone.

## What it costs

`hsz : ∀ T, ∃ n, core.mem.size_of T = ok n` no longer elaborates, since an
arbitrary `T` has no instance:

```
error: failed to synthesize instance of type class RustSized T
```

So the affected statements in `NoPanicRemodel.lean` and `NoPanic.lean` drop the
hypothesis. That is a net simplification, but it does mean the diff touches your
theorem statements, not only the generated files. A type used at `size_of` with
no instance becomes a build error rather than a silent assumption, which I think
is the behaviour you want, though it is a change in failure mode worth flagging.

## Where the size facts live, and what the proofs actually check

Worth being precise about scope, because it is easy to over-read the value
lemmas. The no-panic theorems do not depend on the sizes at all. I confirmed this
before building the typeclass version: with `size_of` modelled as `ok 0#usize`
for every type, meaning every struct has size zero, the whole thing still builds
and the axiom audit is byte-identical. `parse_one` builds every reader at
`pos = 0` and `skip` returns an `Err` value rather than failing, so no-panic is
insensitive to what `type_to_size` returns.

So the value lemmas are not load-bearing for `parse_one_no_panic`, and I am not
claiming they strengthen it. What they do is give the layout facts a checkable
home in Lean instead of leaving them implicit in the model. The authority for the
sizes stays where you already put it, the
`const _: () = { assert!(size_of::<..>() == ..) }` blocks in `remodel/src/lib.rs`,
which is the right place because that is where the real `#[repr(C)]` types are.
The Lean lemmas mirror those assertions so a drift between the two shows up as a
build failure on the Lean side too.

For what it is worth I re-derived the numbers from
`include/uapi/linux/android/binder.h` (blob
`701cad36de43a4743d0f2c1b6ff8132dccc16bd5`) rather than copying yours, applying
`#[repr(C)]` layout to the header's field lists under
`typedef __u64 binder_size_t; typedef __u64 binder_uintptr_t;`. I get flat 24,
fd 24, buffer 40, fd_array 32, matching.

## Two caveats

The patch edits Aeneas-generated files, so re-running the extraction overwrites
it. The durable fix is a `@[rust_fun "core::mem::size_of"]` model in the Aeneas
standard library. I checked `c2015b86` and there is no such registration anywhere
under `backends/lean/Aeneas/`, so this is not a local misconfiguration. Given
Nadrieril's note on #1199 that Aeneas has no models for layouts or byte
representations, a `RustSized`-style class carrying per-type sizes may be a
reasonable shape to propose upstream. Glad to write that up if you think it is
worth raising.

There is also a fallback on branch `discharge-size-of-axiom` that removes the
axiom without altering the signature:

```lean
opaque rustSizeOf (T : Type) : Std.Usize
def core.mem.size_of (T : Type) : Result Std.Usize := ok (rustSizeOf T)
```

That version needs no instances and no edits to your theorem statements, but it
proves nothing about the sizes. I would use the typeclass version and am
offering the other only in case you would rather keep the extracted signature
exactly as Aeneas emits it.
