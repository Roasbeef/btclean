import BtcLean.Impl.ISA.X86.LoopLibrary

/-!
  # The library also serves the P2SH case of Step on x86-64

  Besides the calls of the opcodes a P2SH spend needs one more runtime call: Step
  appends the redeem script to the list of scripts.

  Checked claims:
  * The library that meets all contracts of the loop also meets this one.
-/

namespace BtcLean.Impl.ISA.X86.Services

open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

/-- The runtime of the model appends to the list of scripts. -/
theorem redeem_services {p : Permissions} {A : GoBump writerAssert} (u : Usable p A) (d : Nat) :
    PayToHash.Grows p (loopLibrary A) A.heap d := by
  intro I start s e h1 h2 h3 type h5 h6 h7 h8
  have old := (spends (depth := d) (fee := 32) u).grows I start s e h1 h2 h3 type h5 h6 h7 h8
  refine Library.over_pass ?_ (Library.over_pass (no_reply e.run.pc (by decide)) old)
  unfold loopReply
  rw [ite_eq_right fun both => absurd (type.symm.trans both.2) (by decide),
    ite_eq_right fun four => absurd (e.run.pc.symm.trans four) (by decide)]

end BtcLean.Impl.ISA.X86.Services
