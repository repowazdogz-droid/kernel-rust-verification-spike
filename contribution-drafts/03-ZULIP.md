# DRAFT ZULIP MESSAGE — NOT SENT. For Warren's review.
# Thread: rust-for-linux.zulipchat.com > General >
#   "Verifying Binder's parsing of userspace input in Lean 4"
# Send AFTER the issue is filed, same day, with the real issue number
# substituted for NN below.

---

Following the Binder verification spike posted here, I have a patch that removes
the opaque `core.mem.size_of` axiom, so `parse_one_no_panic` now depends only on
the standard Lean axioms: runtimeverification/kernel-rust-verification-spike#NN

The part that might interest people beyond this one driver is that the per-type
sizes can be pinned in Lean after all, by giving `size_of` a typeclass argument
carrying the size, which Aeneas's `@[rust_fun]` hook accepts and which leaves
every generated call site untouched; the flat/fd/buffer/fd_array sizes then
become `rfl` lemmas that fail the build if an instance drifts from the
`#[repr(C)]` layout.

Aeneas ships no model for `core::mem::size_of` at all, which is the same
layout-erasure gap Nadrieril described on AeneasVerif/aeneas#1199, so I would be
glad to hear whether a per-type size class is the right thing to propose
upstream.
