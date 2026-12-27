import BtcLean.Impl.ISA.X86.Chain.SetFrame.InsertSaved
import BtcLean.Impl.ISA.X86.Chain.SetFrame.InsertSite
import BtcLean.Impl.ISA.X86.Chain.SetFrame.SetCover

/-!
  # The frame of the insertion into a set in Core on x86-64

  `std::set<COutPoint>::insert` walks from the root to the place of the new
  outpoint. If the set does not have it yet, the function makes a node and adds it
  to the tree.

  Checked claims:
  * `insertExit`: the end of the function returns the address of the node. DL tells
    whether the outpoint is new.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE put)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Wide (Keeps)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs h : Word} {r u : Nat → Word} {m heap : Memory}
  {g : Flags} {post : State → Prop}

/-- The registers of the function. -/
structure InsertRegs (h : Word) (r u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u4 : u 4 = r 4 - 72#64
  /-- The outpoint. -/
  u5 : u 5 = r 6
  /-- The set. -/
  u13 : u 13 = r 7
  /-- The header. -/
  u14 : u 14 = h
  /-- The direction flag is clear. -/
  df : Forward u

/-- The other registers do not matter. -/
theorem InsertRegs.other {j : Nat} {v : Word} (regs : InsertRegs h r u)
    (free : j ∉ [4, 5, 13, 14, 48]) : InsertRegs h r (put u j v) := by
  obtain ⟨u4, u5, u13, u14, df⟩ := regs
  have at_ (i : Nat) (mem : i ∈ [4, 5, 13, 14, 48]) : put u j v i = u i :=
    ite_eq_right fun same : i = j => free (same ▸ mem)
  refine ⟨(at_ 4 (by simp)).trans u4, (at_ 5 (by simp)).trans u5, (at_ 13 (by simp)).trans u13,
    (at_ 14 (by simp)).trans u14, ?_⟩
  rw [Forward, at_ 48 (by simp)]
  exact df

set_option maxRecDepth 65536 in
/-- The end of the function. -/
theorem insertExit (host : Host p lib fs) (link : Canonical (readLE m (r 4) 8))
    (stack : Owned (reads p) (writes p) 16 (r 4 - 4184#64, 4184)) (top : Shown (reads p) 8 (r 4, 8))
    (saved : InsertSaved p fs r m heap) (regs : InsertRegs h r u)
    (next : ∀ q g, q 0 = u 3 → q 2 = ((u 0).setWidth 8).setWidth 64 → q 4 = r 4 + 8#64 →
      Keeps Wide.saved q r → Forward q → Leads p lib ⟨readLE m (r 4) 8, q, g, heap, fs⟩ post) :
    Leads p lib ⟨coreAMD64SetInsertBase + 216#64, u, g, heap, fs⟩ post := by
  obtain ⟨u4, u5, u13, u14, df⟩ := regs
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  obtain ⟨code, back, s15, s14, s13, s12, s5, s3, sg⟩ := saved
  have code' := code .setInsert
  x_run code'
  x_run code'
  refine next _ _ ?_ ?_ ?_ ?_ ?_
  · x_fact
  · x_fact
  · x_fact
  · x_keeps
  · x_fact

end BtcLean.Impl.ISA.X86.Chain
