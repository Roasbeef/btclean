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

/-- Every form of a transaction. -/
theorem txForms (site : TxSite p r a b size) (owns : ReaderOwns H r a b (r 11) size 4992 16 m)
    (env : ParseHost p lib H cell kind v m) (feed : StreamAt p H a b size bs m)
    (pair : PairAt p H (r 10) a m) (allow : WitnessAllowed p (r 10) m)
    (room : Room H m (3 * bs.length + 100 + scriptRoom)) :
    Leads p lib ⟨coreRV64ReadTxBase, r, m⟩ fun t =>
      (∃ o ver tail, Codec.decode bs = some (ver, tail) ∧ tail.length ≤ bs.length ∧
        TxDrafted p lib H cell kind v r m a b size o ver (3 * bs.length) tail t) ∨
      (Codec.decode (α := UInt32) bs = none ∧ Thrown t) := by
  refine (txStart site owns env feed pair allow room).bind fun t done => ?_
  rcases done with ⟨o, ver, tail, found, less, at_, t10, t11, s⟩ | ⟨none, thrown⟩
  swap
  · exact .done (.inr ⟨none, thrown⟩)
  obtain ⟨pc, u, heap⟩ := t
  dsimp only at at_ t10 t11 s
  subst at_
  obtain ⟨mid, u2, u22, u8, kept, ⟨i1, i2, i3⟩, z1, z2, z3⟩ := s
  have env := mid.env
  have ⟨host, fail, heaps, code, known, _, _, _⟩ := env
  have code' := code .readTx
  rv_run code'
  refine (txInputs (u := put u 1 (coreRV64ReadTxBase + 302#64)) site owns mid i1 i2 i3
    (by rv_fact; decide)
    (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_fact) (by rv_keeps)
    (room.after mid.since (by omega))).bind fun t done => ?_
  have goal {t : State} (h : TxDrafted p lib H cell kind v r m a b size o ver (3 * bs.length) tail t) :
      (∃ o ver tail, Codec.decode bs = some (ver, tail) ∧ tail.length ≤ bs.length ∧
        TxDrafted p lib H cell kind v r m a b size o ver (3 * bs.length) tail t) ∨
      (Codec.decode (α := UInt32) bs = none ∧ Thrown t) :=
    .inl ⟨o, ver, tail, found, by omega, h⟩
  rcases done with ⟨ins, rest, d, next, took, at_, t2, t22, t8, kept, mid, opened, same, header⟩ |
    ⟨none, thrown⟩
  swap
  · exact .done (goal (.inr ⟨rest_none none, thrown⟩))
  obtain ⟨pc, w, m1⟩ := t
  dsimp only at at_ t2 t22 t8 kept mid opened same header
  obtain rfl : pc = coreRV64ReadTxBase + 302#64 := at_.trans (by rv_fact)
  have paid : 1 + cost 3 tail rest + 3 * rest.length ≤ 3 * bs.length := by unfold cost; omega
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
    · exact .done (goal done)
    obtain ⟨pc, w, m2⟩ := t
    dsimp only at at_ s
    subst at_
    rw [rest_zero next empty] at goal
    exact ((txVectors site owns room (Nat.le_refl _) s (by simp at paid; omega)).bind
      (txWitness site owns room (Nat.le_refl _) nonzero)).mono fun _ => goal
  · exact (txLegacy site owns room (Nat.le_refl _) mid paid opened empty next took z1' z2' z3' t2 t8
      t22 kept).mono fun _ => goal

end BtcLean.Impl.ISA.RV64.Parse
