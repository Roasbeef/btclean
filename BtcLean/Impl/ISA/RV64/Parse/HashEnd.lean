import BtcLean.Impl.ISA.RV64.Parse.HashWitness

/-!
  # The end of the hash of a transaction in Core on RV64

  Checked claims:
  * `hashEnd`: the lock time comes last, and the function returns.
-/

namespace BtcLean.Impl.ISA.RV64.Parse

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open BtcLean.Serialize
open Core.Sha (Buffered)
open Chain Wide

variable {p : Permissions} {lib : Library} {cell h : Word} {m heap : Memory}
  {r u : Nat → Word} {message : List UInt8} {time : UInt32}

/-- The registers that the end of the function needs. -/
structure HashEndRegs (r : Nat → Word) (cell : Word) (u : Nat → Word) : Prop where
  /-- The stack pointer. -/
  u2 : u 2 = r 2 - 160#64
  /-- The stream. -/
  u9 : u 9 = r 11
  /-- The transaction. -/
  u19 : u 19 = r 10
  /-- The address of the guard. -/
  u23 : u 23 = cell
  /-- Registers that the function never touches. -/
  kept : Keeps [3, 4, 26, 27] u r

set_option maxRecDepth 65536 in
/-- The lock time, the check of the guard and the return. -/
theorem hashEnd (sink : HashSink p r (r 11) h 4320 m) (short : message.length < 2 ^ 63)
    (s : Hashing p lib cell h r m message (Codec.encode time) heap)
    (given : Given p 8 (r 10, 56)) (value : readLE heap (r 10 + 52#64) 4 =
      time.toBitVec.setWidth 64) (regs : HashEndRegs r cell u) :
    Leads p lib ⟨coreRV64HashTxBase + 476#64, u, heap⟩
      (Returned ⟨coreRV64HashTxBase, r, m⟩ [(r 2 - 4320#64, 4320), (h, 104)] fun _ heap =>
        Buffered heap h message) := by
  have ⟨shown, fixed⟩ := given
  have ⟨link, stack, stream, target, object, one, two, three⟩ := sink
  have ⟨u2, u9, u19, u23, kept⟩ := regs
  have code' := s.env.code .hashTx
  have target' : readLE heap (r 11 + 8#64) 8 = h := by
    have changed := s.changes
    rv_fact
  rv_run code'
  refine leads_pause (known := fun out => Changes [(r 2 - 4320#64, 4216)] heap out ∧
    readLE out (r 2 - 144#64) 4 = time.toBitVec.setWidth 64)
    ⟨by region, by rv_fact; exact signed_word _⟩ fun m2 ⟨stores, value⟩ => ?_
  have s : Hashing p lib cell h r m message (Codec.encode time ++ []) heap := by
    rwa [List.append_nil]
  have s := s.stores sink stores
  refine (Hashing.write (al := 4) (n := 4) sink short s (by rv_fact; decide) (by rv_fact)
    (by rv_fact) (by rv_fact) (encodeBitVecLE_length 4 _)
    (by rv_fact; exact spells_number (by rv_fact))
    (by rv_side) (by rv_side) (by rv_side)).bind fun t done => ?_
  obtain ⟨pc, w', m3⟩ := t
  obtain ⟨at_, held, s, frozen, -⟩ := done
  dsimp only at at_ held s frozen
  obtain rfl : pc = coreRV64HashTxBase + 492#64 := at_.trans (by simp only [↓readPut]; rfl)
  have w2 : w' 2 = r 2 - 160#64 := by rv_fact
  have w23 : w' 23 = cell := by rv_fact
  have wk : Keeps [3, 4, 26, 27] w' r := by rv_keeps
  clear held stores
  have ⟨env, s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, sg, prior, since⟩ := s
  have ⟨slot, slotFixed, slotValue, guard, guardFixed, _, _, _⟩ := env.host
  have code' := s.env.code .hashTx
  rv_run code'
  rv_run code'
  rv_return
  obtain ⟨done, all, prior⟩ := prior
  rwa [← all, List.append_nil]

end BtcLean.Impl.ISA.RV64.Parse
