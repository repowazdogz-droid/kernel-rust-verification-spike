# DRAFT ISSUE — for runtimeverification/kernel-rust-verification-spike
# NOT SENT. For Warren's review.
# Suggested title: Discharging the opaque `core.mem.size_of` axiom (patch ready, offering a PR)

---

Your README lists this first under "Next":

> Discharge the opaque `size_of` axiom (model `core.mem.size_of` as a concrete
> constant) so `parse_one_no_panic` depends only on the standard Lean axioms.

I have a patch that does it. Branch:
https://github.com/repowazdogz-droid/kernel-rust-verification-spike/tree/discharge-size-of-axiom

Happy to open a PR if you want it. Writing it up first because one part of the
result argues against the parenthetical in your own "Next" line, and you should
get to disagree before I send code.

## Before and after

Baseline at `851cade9`, Lean 4.31.0, Aeneas `c2015b86`:

```
'NoPanicRemodel.parse_one_no_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 spike_binder_remodel.core.mem.size_of]
```

After:

```
'NoPanicRemodel.type_to_size_no_panic_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'NoPanicRemodel.size_no_panic_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'NoPanicRemodel.parse_one_no_panic_uncond' depends on axioms: [propext, Classical.choice, Quot.sound]
'NoPanicRemodel.parse_one_no_panic' depends on axioms: [propext, Classical.choice, Quot.sound]
```

`lake build` completes successfully (1702 jobs). `NoPanic.lean:96`
(`ptr_align_no_panic`) is untouched and still `sorry`.

## The change

```lean
opaque rustSizeOf (T : Type) : Std.Usize

@[rust_fun "core::mem::size_of"]
def core.mem.size_of (T : Type) : Result Std.Usize := ok (rustSizeOf T)

theorem core.mem.size_of_total (T : Type) : ∃ n, core.mem.size_of T = ok n :=
  ⟨_, rfl⟩
```

applied at the axiom site in both `SpikeBinderRemodel.lean` and
`SpikeBinderReduced.lean`, plus `size_of_total` discharging the `hsz`
hypothesis in `NoPanicRemodel.lean` to give unconditional corollaries. The
signature is unchanged, so every existing statement still elaborates and none
of your proofs needed editing.

What it encodes: Rust's `size_of::<T>()` is total for every `Sized` T. The
axiom permitted `fail`, which is false of Rust, so the definition is strictly
closer to the source than the axiom was. `opaque` requires an inhabitant and is
conservative, unlike `axiom` it does not extend the theory. I checked that it
does not register an axiom itself, with a probe theorem over an `opaque`
constant reporting only `[propext, Classical.choice, Quot.sound]`.

## Why not a concrete constant

The README says "model `core.mem.size_of` as a concrete constant". I tried to
and I think it cannot be done faithfully, for two reasons.

First, Lean has no decidable equality on `Type`. The extracted signature is
`size_of (T : Type) : Result Std.Usize`, so the type is the only argument. A
classical `if T = uapi.flat_binder_object then ok 24#usize else ...` chain
elaborates, but its branch conditions are not decidable and no value lemma is
provable from it.

Second, two of the four types are not provably distinct. As generated:

```lean
structure uapi.flat_binder_object where
  hdr : uapi.binder_object_header
  flags : Std.U32
  __bindgen_anon_1 : Std.U64
  cookie : Std.U64

structure uapi.binder_fd_object where
  hdr : uapi.binder_object_header
  pad_flags : Std.U32
  __bindgen_anon_1 : Std.U64
  cookie : Std.U64
```

These differ only in a field name. They are isomorphic and of equal
cardinality, and without univalence Lean cannot prove
`uapi.flat_binder_object ≠ uapi.binder_fd_object`. So the chain's branches are
unresolvable even classically.

The root cause is the one Nadrieril named on AeneasVerif/aeneas#1199: Aeneas
has no model of layouts or byte representations, so the type argument reaching
Lean carries no recoverable size information.

## The negative control, which is the part I would most like checked

I ran two controls on a scratch branch.

Making the model partial (`fail`) breaks the build at the totality theorem:

```
error: SpikeBinderRemodel.lean:45:6: Application type mismatch: The argument
  rfl
has type  ?m.9 = ?m.9
but is expected to have type  size_of T = ok ?m.7
```

so totality is load-bearing rather than incidental.

Then I set the model to a definite wrong value, `ok 0#usize` for every type,
meaning every struct has size zero. It still builds, and the axiom audit is
byte-identical to the correct run:

```
'NoPanicRemodel.parse_one_no_panic' depends on axioms: [propext, Classical.choice, Quot.sound]
Build completed successfully (1697 jobs).
```

No theorem in the repo depends on the size values. That is why I left the value
unspecified rather than writing a 24/40/32 table: such a table would look like
checked fidelity while being decoration that no proof inspects, and
`#print axioms` would not tell a reader the difference. The honest place for
those numbers is where you already have them, the `const _: () = { assert!(...) }`
blocks in `remodel/src/lib.rs`.

For what it is worth I re-derived those numbers independently from
`include/uapi/linux/android/binder.h` (blob `701cad36de43a4743d0f2c1b6ff8132dccc16bd5`),
applying `#[repr(C)]` layout to the header's field lists under
`typedef __u64 binder_size_t; typedef __u64 binder_uintptr_t;`. I get flat 24,
fd 24, buffer 40, fd_array 32, matching your assertions.

## Two caveats

`#print axioms` does not track `opaque` constants, so the audit alone will not
tell a reader that `rustSizeOf` is unspecified. That is why `size_of_total` is
stated explicitly and commented at the declaration site.

The patch edits Aeneas-generated files, so re-running the extraction overwrites
it. The durable fix is a `@[rust_fun "core::mem::size_of"]` model in the Aeneas
standard library. I checked the pinned commit `c2015b86` and there is no such
registration anywhere in `backends/lean/Aeneas/`, so this is not a local
misconfiguration. If you think that is worth raising upstream alongside #1199 I
am glad to write it up, since the layout erasure is the same root cause.

## Scope

`ptr_align_no_panic` stays `sorry`. `size_of` totality is one of its three
stated obstructions, and it also needs `n ≥ 1` for `size_of Usize`, which is
exactly a value fact and therefore not available for the reason above. It does
not fall out of this change.
