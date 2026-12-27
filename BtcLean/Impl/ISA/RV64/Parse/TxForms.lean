import BtcLean.Impl.ISA.RV64.Parse.TxWitness

/-!
  # All forms of a transaction in Core's transaction reader on RV64

  Checked claims:
  * `txForms`: the function brings everything but the lock time to memory, or it
    throws where the decoder refuses.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE put)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open CoreSpend (Data)
open Chain Wide

variable {p : Permissions} {lib : Library} {H : Heap (Data p)} {cell kind v a b : Word}
  {size : Nat} {bs : List UInt8} {m : Memory} {r : Nat → Word}

set_option maxRecDepth 65536 in
/-- The code behind the first allocation. It has read the version `ver`, and the
bytes `tail` are left. -/
theorem txParts (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (s : TxMid p lib H cell kind v r m a b size o ver 0 tail m) (u2 : u 2 = r 2 - 368#64)
    (u22 : u 22 = r 10) (u8 : u 8 = 1#64) (u10 : u 10 = r 10) (u11 : u 11 = r 2 - 176#64)
    (kept : Keeps [3, 4] u r)
    (ins : readLE m (r 2 - 176#64) 8 = 0#64 ∧ readLE m (r 2 - 168#64) 8 = 0#64 ∧
      readLE m (r 2 - 160#64) 8 = 0#64)
    (outs : readLE m (r 2 - 152#64) 8 = 0#64 ∧ readLE m (r 2 - 144#64) 8 = 0#64 ∧
      readLE m (r 2 - 136#64) 8 = 0#64)
    (room : Room H m (3 * tail.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreRV64ReadTxBase + 298#64, u, m⟩
      (TxDrafted p lib H cell kind v r m a b size o ver (3 * tail.length) tail) := by
  have mid := s
  obtain ⟨i1, i2, i3⟩ := ins
  obtain ⟨z1, z2, z3⟩ := outs
  have env := mid.env
  have ⟨host, fail, heaps, code, known, _, _, _, _⟩ := env
  have code' := code .readTx
  rv_run code'
  refine (txInputs (u := put u 1 (coreRV64ReadTxBase + 302#64)) site owns mid i1 i2 i3
    (by rv_fact; decide)
    (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    (room.less (by omega))).bind fun t done => ?_
  rcases done with ⟨ins, rest, d, next, took, at_, t2, t22, t8, kept, mid, opened, same, header⟩ |
    ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨rest_none none, thrown⟩)
  obtain ⟨pc, w, m1⟩ := t
  dsimp only at at_ t2 t22 t8 kept mid opened same header
  obtain rfl : pc = coreRV64ReadTxBase + 302#64 := at_.trans (by rv_fact)
  have paid : 0 + cost 3 tail rest + 3 * rest.length ≤ 3 * tail.length := by unfold cost; omega
  have z1' : readLE m1 (r 2 - 152#64) 8 = 0#64 := by clear same; rv_fact
  have z2' : readLE m1 (r 2 - 144#64) 8 = 0#64 := by clear same; rv_fact
  have z3' : readLE m1 (r 2 - 136#64) 8 = 0#64 := by clear same; rv_fact
  by_cases empty : ins.val = []
  · rw [empty] at opened
    obtain ⟨i1', i2', i3'⟩ := opened.zeros
    refine (txFlag site owns room (Nat.le_refl _) mid paid (rest_zero next empty) i1'
      (by rwa [show r 2 - 168#64 = r 2 - 176#64 + 8#64 by bv_omega])
      (by rwa [show r 2 - 160#64 = r 2 - 176#64 + 16#64 by bv_omega])
      z1' z2' z3' t2 t8 t22 kept).bind fun t done => ?_
    rcases done with done | ⟨f, tail', rfl, nonzero, at_, s⟩
    · exact .done done
    obtain ⟨pc, w, m2⟩ := t
    dsimp only at at_ s
    subst at_
    rw [rest_zero next empty]
    exact ((txVectors site owns room (Nat.le_refl _) s (by simp at paid; omega)).bind
      (txWitness site owns room (Nat.le_refl _) nonzero)).mono fun _ done => by
      rw [rest_zero next empty] at done
      exact done
  · exact (txLegacy site owns room (Nat.le_refl _) mid paid opened empty next took z1' z2' z3' t2 t8
      t22 kept).mono fun _ => id

end BtcLean.Impl.ISA.RV64.Parse
