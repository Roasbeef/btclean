import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.HeaderChecks
import BtcLean.Impl.ISA.X86.Chain.AcceptHeader.JudgedLog

/-!
  # The proof of work in `AcceptBlockHeader` of Core on x86-64

  Checked claims:
  * `accept_checked`: a new header with a wrong proof of work is rejected.
-/

namespace BtcLean.Impl.ISA.X86.Chain.AcceptHeader

open BtcLean.Consensus
open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Frozen Keeps)
open BtcLean.Impl.ISA.RV64.Chain hiding Source Handed Host
open BtcLean.Impl.ISA.RV64.Chain.AcceptHeader (acceptCost)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {P : HeaderChainParams}
  {genesis : Hash256} {I : HeaderIndex} {x : BlockHeader} {fs a c log : Word}
  {R : List (Word × Nat)} {d : Nat} {r u : Nat → Word} {m heap : Memory}
  {shows : Nat → Prop} {g : Flags}

set_option maxRecDepth 65536 in
/-- The function checks the proof of work of a new header. -/
theorem accept_checked (now : Inside p H fs x R d [] r m heap)
    (site : Site p lib H P genesis I x fs a c r m) (cover : Cover p lib H shows log c)
    (all : stackOf r ∈ R) (verdict : (r 2, 72) ∈ R) (fresh : FreshState (user p) H (r 2) heap)
    (few : d + 24 ≤ acceptCost I) (regs : Regs c r u heap) (u6 : u 6 = a) :
    Leads p lib ⟨coreAMD64AcceptBlockHeaderBase + 928#64, u, g, heap, fs⟩ fun s =>
      P.pow.checkProofOfWork x.hash x.bits = true ∧
          Reached (coreAMD64AcceptBlockHeaderBase + 1104#64) fs (fun v out => Regs c r v out ∧
            Inside p H fs x R (d + 4) [] r m out ∧ FreshState (user p) H (r 2) out) s ∨
        P.pow.checkProofOfWork x.hash x.bits ≠ true ∧
          Reached (coreAMD64AcceptBlockHeaderBase + 198#64) fs
            (Refused p H fs R (d + 24) r 4#64 m) s := by
  have ⟨u4, u5, u3, u12, u13, u14, u15, df, s2, s8⟩ := regs
  have stack := site.stack
  have ⟨guard, guardFixed, keep, bytes, null⟩ := site.host
  have code' := now.frame.code.index .acceptBlockHeader
  simp only [subLiteral] at s2 s8
  x_run code'
  x_heap (now.work site cover all verdict fresh (w4 := by x_fact) (w7 := by x_fact)
    (w6 := by x_fact) (few := by omega) (w2 := by x_fact) (w1 := by x_side))
    with q out same keeps answer
  obtain ⟨locals, answer⟩ := answer same
  have s2 := state_kept locals s2
  have s8 : readLE out (r 4 + 18446744073709551416#64) 1 = ((r 8).setWidth 8).setWidth 64 := by
    x_fact
  rcases answer with ⟨valid, yes, now, fresh⟩ | ⟨valid, no, s, v, judged⟩
  · have code' := now.frame.code.index .acceptBlockHeader
    x_run code' 1104 959
    refine leads_branch (fun no => absurd (yes.symm.trans no) (by decide)) fun _ => ?_
    refine .done (.inl ⟨valid, rfl, rfl, ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, now, fresh⟩)
    all_goals x_fact
  · have code' := judged.now.frame.code.index .acceptBlockHeader
    x_run code' 1104 959
    refine leads_branch (fun _ => ?_) fun some => absurd no some
    refine (judged_first judged site cover all (by omega)
      ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩).mono ?_
    case refine_11 => exact fun s done => .inr ⟨valid, done⟩
    all_goals x_fact

end BtcLean.Impl.ISA.X86.Chain.AcceptHeader
