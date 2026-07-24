# DRAFT ZULIP MESSAGE — NOT SENT. For Warren's review.
# Thread: rust-for-linux.zulipchat.com > General >
#   "Verifying Binder's parsing of userspace input in Lean 4"
# Three sentences, as scoped.

---

Following the Binder verification spike posted here, I have a patch that
discharges the opaque `core.mem.size_of` axiom, so `parse_one_no_panic` now
depends only on the standard Lean axioms and holds unconditionally:
https://github.com/repowazdogz-droid/kernel-rust-verification-spike/tree/discharge-size-of-axiom

The one interesting wrinkle is that the per-type sizes cannot be modelled
faithfully on the Lean side at all, because Aeneas erases layout and two of the
Binder UAPI structs differ only in a field name, so they are not provably
distinct types; a negative control setting every size to zero still builds and
still passes the axiom audit.

I have written it up as an issue for Runtime Verification rather than opening a
PR directly, and I would be glad to hear whether the upstream fix in Aeneas
(a `rust_fun` model for `core::mem::size_of`) is something people here want.
