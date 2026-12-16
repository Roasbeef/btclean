import BtcLean.Impl.ISA.RV64.EngineWitnessProofRequest

/-!
  # An explicit response to the RV64 ECDSA request

  Checked claims:
  * The primitive evaluates the measured three slices and returns their Boolean.
  * Private scratch and the seven argument spills preserve the reached caller link.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {m heap scratch : Memory} {t c a b u v : State}
  {body : TxBody} {i : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}

open BtcLean.Script.Sighash

variable {y z j s w x : State} {h sig : List UInt8} {input : TxIn}
  {signature key : Script.Token} {tx : Tx}

variable {d e f g k : State}

/-- The normal prologue spills all key words, the DER pointer and
all digest words. The intervening two slots are outside those stores. -/
def proofSpills (g : State) : Memory :=
  let sp := g.regs 2
  let r := g.regs
  let m := storeLE 8 g.mem (sp + 32) (r 13)
  let m := storeLE 8 m (sp + 24) (r 12)
  let m := storeLE 8 m (sp + 16) (r 11)
  let m := storeLE 8 m (sp + 8) (r 10)
  let m := storeLE 8 m (sp + 72) (r 8)
  let m := storeLE 8 m (sp + 64) (r 17)
  storeLE 8 m (sp + 56) (r 16)

/-- The entire private stack can vary on this response. -/
def proofEffect (scratch : Memory) (g : State) : Memory :=
  fun x => if (x - 0x7000).toNat < proofScratch then scratch x else proofSpills g x

/-- This scoped primitive models ECDSA verification only on the
reached ordinary-stack branch, using the three incoming memory slices. -/
def proofReply (scratch : Memory) (g : State) : Option State :=
  if g.pc = btcdRV64ECDSAVerifyBase ∧ g.regs 1 = btcdRV64VerifySigCheckBase + 106 ∧
      g.regs 2 = cryptoSP ∧ g.regs 27 = 0x6000 ∧
      (readLE g.mem (g.regs 27 + 16) 8).toNat < (g.regs 2 + -96).toNat ∧
      (0 < (g.regs 11).toNat ∧ (g.regs 11).toNat ≤ 520 ∧
        (g.regs 11).toNat ≤ (g.regs 12).toNat ∧ (g.regs 14).toNat < 520 ∧
        (g.regs 14).toNat ≤ (g.regs 15).toNat ∧ g.regs 17 = 32 ∧ g.regs 8 = 32) then
    some (resume g (parseBit (proofVerdict g)) (proofEffect scratch g))
  else none

/-- The measured request meets the response preconditions regardless
of the Boolean value or the choice of private scratch. -/
theorem ProofRequest.acceptOf {msgBytes : List UInt8}
    (request : ProofRequest signature key g msgBytes) (scratch : Memory) :
    proofReply scratch g =
      some (resume g (parseBit (proofVerdict g)) (proofEffect scratch g)) := by
  unfold proofReply
  exact ite_eq_left ⟨request.pc, request.link, request.caller.1, request.caller.2,
    request.guard, request.bounds⟩

/-- The measured request meets the response preconditions regardless
of the Boolean value or the choice of private scratch. -/
theorem ProofRequest.accept (request : ProofRequest signature key g) (scratch : Memory) :
    proofReply scratch g =
      some (resume g (parseBit (proofVerdict g)) (proofEffect scratch g)) :=
  request.acceptOf scratch

/-- Only the seven words inside the caller's outgoing arguments are spilled. -/
theorem proofSpills_frame (sp : g.regs 2 = cryptoSP) :
    Framed g.mem (proofSpills g) (cryptoSP + 8) 72 := by
  intro x n gap
  rw [proofSpills, sp]
  have sub : ∀ j : Nat, j + 8 ≤ 72 → DisjointRead (cryptoSP + word (8 + j)) 8 x n := by
    intro j hj
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact gap.storeField j 8 hj
  exact ((sub 48 (by decide)).read_store _ _).trans
    (((sub 56 (by decide)).read_store _ _).trans
    (((sub 64 (by decide)).read_store _ _).trans
    (((sub 0 (by decide)).read_store _ _).trans
    (((sub 8 (by decide)).read_store _ _).trans
    (((sub 16 (by decide)).read_store _ _).trans
     ((sub 24 (by decide)).read_store _ _))))))

/-- Outside the private stack the response retains precisely the spill memory. -/
theorem proofPrivate_frame (scratch : Memory) (g : State) :
    Framed (proofSpills g) (proofEffect scratch g) 0x7000 proofScratch := by
  intro x n away
  induction n with
  | zero => simp only [readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => away j (by omega))]
    simp only [proofEffect, ite_eq_right (Nat.not_lt.mpr (away n (by omega)))]

/-- The service preserves the incoming return address and all bytes
outside its private stack and the argument area. -/
theorem proofEffect_frame (scratch : Memory) (sp : g.regs 2 = cryptoSP) :
    readLE (proofEffect scratch g) cryptoSP 8 = readLE g.mem cryptoSP 8 ∧
    Framed g.mem (proofEffect scratch g) 0x7000 (proofScratch + 80) := by
  have first := proofSpills_frame sp
  have second := proofPrivate_frame scratch g
  refine ⟨(second _ _ (separate (by decide) (by decide) (by decide))).trans
    (first _ _ (separate (by decide) (by decide) (by decide))), ?_⟩
  intro x n gap
  exact (second _ _ (fun j hj => le_trans (Nat.le_add_right proofScratch 80) (gap j hj))).trans
    (first _ _ (gap.storeField (proofScratch + 8) 72 (by decide)))

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
