# Plan: discharge the opaque `core.mem.size_of` axiom
---

# CORRECTION (added after the typeclass spike)

**§2 below is wrong as written, and the change shipped on `spike-typeclass`
supersedes it.** §2 claimed a concrete per-type constant model is impossible.
That is true only for the *unmodified* extracted signature
`size_of (T : Type) : Result Std.Usize`. It is false if the signature is allowed
to carry an instance argument:

```lean
class RustSized (T : Type) where
  size : Std.Usize

@[rust_fun "core::mem::size_of"]
def core.mem.size_of (T : Type) [inst : RustSized T] : Result Std.Usize :=
  ok inst.size

instance : RustSized uapi.flat_binder_object := ⟨24#usize⟩
instance : RustSized uapi.binder_fd_object := ⟨24#usize⟩
instance : RustSized uapi.binder_buffer_object := ⟨40#usize⟩
instance : RustSized uapi.binder_fd_array_object := ⟨32#usize⟩
instance : RustSized Std.Usize := ⟨8#usize⟩
```

Aeneas's `@[rust_fun]` attribute accepts this, and the generated call sites
`core.mem.size_of uapi.flat_binder_object` elaborate unchanged by instance
synthesis. The per-type sizes then become provable by `rfl`, and
`type_to_size` computes:

```
theorem size_of_binder_buffer_object : core.mem.size_of uapi.binder_buffer_object = ok 40#usize := rfl
theorem type_to_size_ptr : type_to_size BINDER_TYPE_PTR = ok (some 40#usize)
```

The type-distinctness problem in §2.2 is real but irrelevant here: instance
resolution matches on the type's *head symbol*, which is unique per structure,
and never needs a proof that two structures are unequal.

What the spike cost: the `hsz : ∀ T, ∃ n, core.mem.size_of T = ok n` hypotheses
no longer elaborate (`failed to synthesize instance of type class RustSized T`),
so the affected statements in `NoPanicRemodel.lean` and `NoPanic.lean` drop the
hypothesis entirely. Their proofs get shorter, because every arm now computes:
`unfold type_to_size; split <;> exact ⟨_, rfl⟩`.

What the spike gained beyond the axiom removal:

- Per-type size lemmas, proved, acting as a layout regression gate. Setting the
  `binder_buffer_object` instance to `99#usize` makes them fail to compile
  (`Not a definitional equality`), which is the value-sensitivity the opaque
  model in §4 could not offer.
- `ptr_align`'s size-related obstruction is discharged:
  `∃ n, core.mem.size_of Std.Usize = ok n ∧ 1 ≤ n.val` is now provable. The
  `sorry` at `NoPanic.lean:88` remains, because its `Try`-trait obstruction is
  untouched.

§7's negative control (b) still stands and is still worth stating: the no-panic
theorems themselves do not depend on the size values, under either model. The
typeclass version does not change that. What it changes is that value facts
become *statable and checkable* at all, so the fidelity claim has somewhere to
live in Lean instead of resting only on the Rust assertions.

The opaque model in §4 remains valid and is kept on branch
`discharge-size-of-axiom` as the zero-instance fallback, for the case where
maintainers prefer not to alter the extracted signature.

---


Target: the first item under "Next" in [README.md](README.md) —

> Discharge the opaque `size_of` axiom (model `core.mem.size_of` as a concrete
> constant) so `parse_one_no_panic` depends only on the standard Lean axioms.

Baseline, fork of `runtimeverification/kernel-rust-verification-spike` at
`851cade94f64302f01d1f85d3e1071270d00385d`, Lean 4.31.0, Aeneas `c2015b86`:

```
'NoPanicRemodel.parse_one_no_panic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound,
 spike_binder_remodel.core.mem.size_of]
```

## 1. What the axiom is

Aeneas emits, in both generated files:

```lean
@[rust_fun "core::mem::size_of"]
axiom core.mem.size_of (T : Type) : Result Std.Usize
```

This is Aeneas's fallback for an external function it has no model for. I checked
the Aeneas standard library at the pinned commit: there is **no**
`@[rust_fun "core::mem::size_of"]` registration anywhere in `backends/lean/Aeneas/`,
so this is not a local misconfiguration — Aeneas ships no model for `size_of`.
That is consistent with the maintainers' own statement on
[AeneasVerif/aeneas#1199](https://github.com/AeneasVerif/aeneas/issues/1199):
"Aeneas today does not have any models related to layouts and byte representations".

Being an `axiom` of type `Type → Result Std.Usize`, it admits `fail`. Every
size-dependent theorem therefore has to carry the hypothesis

```lean
(hsz : ∀ T, ∃ n, core.mem.size_of T = ok n)
```

and the axiom shows up in `#print axioms`.

## 2. Why "a concrete constant" cannot be the model

The README suggests modelling `size_of` as a concrete constant. A per-type
constant table is what fidelity would want:

| Rust type | size (bytes, 64-bit) |
|---|---|
| `uapi::flat_binder_object` | 24 |
| `uapi::binder_fd_object` | 24 |
| `uapi::binder_buffer_object` | 40 |
| `uapi::binder_fd_array_object` | 32 |
| `usize` | 8 |

I re-derived these from the kernel UAPI header rather than taking them from this
repo's assertions — see §3. But **they cannot be installed in the Lean model**,
for two independent reasons:

1. **Lean has no decidable equality on `Type`.** The extracted signature is
   `size_of (T : Type) : Result Std.Usize`; the type is the only argument, and
   there is no constructive way to branch on it. A classical `if T = ... then ...`
   chain elaborates, but its branch conditions are not decidable, so no value
   lemma (`size_of flat = ok 24`) can be proved from it. The model would look
   faithful and prove nothing.

2. **Two of the four types are not provably distinct.** As generated:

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

   These differ only in a field *name*. They are isomorphic, of equal cardinality,
   and Lean (without univalence) cannot prove `uapi.flat_binder_object ≠
   uapi.binder_fd_object`. So even classically the chain's branches are
   unresolvable.

**Conclusion:** Aeneas's extraction erases the layout information that the values
would need. No Lean-side model can recover the per-type sizes. Asserting
`24/40/32` in Lean would be decoration that no proof could check — and, per the
warning that a wrong constant is worse than the axiom, decoration that a future
reader might mistake for a checked fact.

## 3. Faithfulness evidence for the sizes (recorded, not installed)

Derived from the kernel UAPI header
`include/uapi/linux/android/binder.h` (`torvalds/linux`, blob sha
`701cad36de43a4743d0f2c1b6ff8132dccc16bd5`), where for the 64-bit configuration
(`#ifdef BINDER_IPC_32BIT` not taken, lines 54–60):

```c
typedef __u64 binder_size_t;
typedef __u64 binder_uintptr_t;
```

Applying `#[repr(C)]` layout by hand to the header's own field lists gives
flat = 24, fd = 24, buffer = 40, fd_array = 32 — matching this repo's
`const _: () = { assert!(size_of::<uapi::binder_buffer_object>() == 40); ... }`
assertions in `remodel/src/lib.rs`. The numbers are right; they simply have no
provable home on the Lean side.

## 4. The model actually used

Replace the axiom with a *total but value-unspecified* definition:

```lean
opaque rustSizeOf (T : Type) : Std.Usize

@[rust_fun "core::mem::size_of"]
def core.mem.size_of (T : Type) : Result Std.Usize := ok (rustSizeOf T)
```

What this encodes, and why it is the faithful choice:

- **It asserts the true fact.** Rust's `size_of::<T>()` is total for every `Sized`
  T — it returns a `usize` and cannot panic. The axiom permitted `fail`, which is
  *false* of Rust. The definition rules `fail` out by construction, so the model
  is strictly closer to Rust than the axiom was.
- **It asserts nothing false.** `rustSizeOf` is unspecified, so no incorrect size
  is claimed for any type.
- **It is conservative, not an extension.** `opaque` requires the type to be
  inhabited and is derived from an actual inhabitant; unlike `axiom` it does not
  extend the theory. Verified empirically: a probe theorem over an `opaque`
  constant reports `[propext, Classical.choice, Quot.sound]` only.
- **The signature is unchanged**, so the generated call sites and all of
  `NoPanicRemodel.lean`'s existing statements still elaborate untouched.

Honest limitation, stated up front: `#print axioms` does not track `opaque`
constants, so the audit alone will not tell a reader that `rustSizeOf` is
unspecified. That is why the totality theorem is stated explicitly and why this
section exists.

## 5. What it flows through

```lean
theorem size_of_total (T : Type) : ∃ n, core.mem.size_of T = ok n := ⟨_, rfl⟩
```

discharges the `hsz` hypothesis of every theorem that carries it, giving
unconditional corollaries:

- `type_to_size_no_panic` → `type_to_size_no_panic'`
- `size_no_panic` → `size_no_panic'`
- **`parse_one_no_panic` → `parse_one_no_panic'`** (the target)

Files touched: `lean/SpikeBinderRemodel.lean`, `lean/SpikeBinderReduced.lean`
(the axiom site in each), `lean/NoPanicRemodel.lean` (theorem + corollaries).

## 6. Out of scope

`NoPanic.lean:96` (`ptr_align_no_panic`) stays `sorry`. Totality of `size_of` is
only one of its three stated obstructions; it also needs a model of the `Try`
trait and `n ≥ 1` for `size_of Usize`, the latter being exactly a *value* fact,
which §2 shows is not available. It does not fall out of this change and is not
in scope for it.

## 7. Negative controls

A wrong-constant control is inapplicable — the model asserts no constant. Two
controls are run instead:

- **(a) Partiality control.** Make the model partial (`fail`). The proofs must
  break, showing totality is load-bearing rather than incidental.
- **(b) Value-insensitivity control.** Give the model a definite wrong value
  (every type has size 0). The proofs must still build — demonstrating that no
  theorem here depends on the values, which is the evidence that §2's refusal to
  assert `24/40/32` costs nothing and that asserting them would have been
  unverifiable.

## 8. The real fix is upstream

This patch edits Aeneas-generated files, so re-running `aeneas -backend lean`
will overwrite it. The durable fix is a `@[rust_fun "core::mem::size_of"]` model
in the Aeneas standard library. Worth raising with the Aeneas maintainers
alongside #1199, since the layout-erasure in §2 is the same root cause.
