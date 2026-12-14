import BtcLean.Impl.ISA.RV64.EngineWitnessShaRequest

/-!
  # Model the reached RV64 Sum256 call

  The primitive reads its input from x10 and x11. This concrete
  reply saves the slice at SP +40, +48 and +56 and allows arbitrary
  bytes in the writable callee region below SP. Neither the proof nor
  the service calls any Script operation to obtain the result.

  Checked claims:
  * The actual request enables the reply with the incoming arguments.
  * The lower scratch changes no disjoint reads. The argument spills
    cover exactly the three designated words. Volatile registers are poisoned.
-/

namespace BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.NewEngine BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {m : Memory} {t u : State}


/-- The primitive writes its 32 result bytes above the saved caller link. -/
def shaOutput (u : State) : Memory :=
  ShaReply.write u.mem (u.regs 10) (u.regs 11) (u.regs 2 + 8)

/-- The three input registers occupy consecutive slots following the digest. -/
def shaArgs (u : State) : Memory :=
  let sp := u.regs 2
  storeLE 8 (storeLE 8 (storeLE 8 (shaOutput u) (sp + 56) (u.regs 12))
    (sp + 48) (u.regs 11)) (sp + 40) (u.regs 10)

/-- The callee may also leave arbitrary bytes below the hash caller. -/
def shaMemory (scratch : Memory) (u : State) : Memory :=
  fun x => if (x - 0x7000).toNat < shaScratch then scratch x else shaArgs u x

/-- This concrete response returns to the received link with the 32-byte
result in memory. Its guard uses only the primitive's machine arguments. -/
def shaReply (scratch : Memory) (u : State) : Option State :=
  if u.pc = btcdRV64Sha256Base ∧ u.regs 1 = btcdRV64Hash160Base + 128 ∧
      u.regs 2 = hashBase old + 16 ∧ 0 < (u.regs 11).toNat ∧ (u.regs 11).toNat ≤ 520 then
    some (resume u 0xdead (shaMemory scratch u))
  else none

/-- Every reached request can use the deterministic reply for any fixed scratch bytes. -/
theorem ShaRequest.reply (req : ShaRequest u) (scratch : Memory) :
    shaReply scratch u = some (resume u 0xdead (shaMemory scratch u)) :=
  ite_eq_left ⟨req.pc, req.link, req.stack, req.size⟩

open BtcLean.Impl.ISA.Scan (Framed)

/-- The lower callee region can vary freely without touching its caller. -/
theorem shaMemory_scratch (scratch : Memory) (u : State) :
    Framed (shaArgs u) (shaMemory scratch u) 0x7000 shaScratch := by
  intro a n away
  induction n with
  | zero => simp only [readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun j hj => away j (by omega))]
    simp only [shaMemory, ite_eq_right (Nat.not_lt.mpr (away n (by omega)))]

/-- Only the 24 argument bytes change beyond the digest. -/
theorem shaArgs_framed (u : State) :
    Framed (shaOutput u) (shaArgs u) (u.regs 2 + 40) 24 := by
  intro a n gap
  have atSlot (off : Nat) (fit : off + 8 ≤ 24) :=
    gap.storeField off 8 fit
  have first := atSlot 0 (by decide)
  have second := atSlot 8 (by decide)
  have third := atSlot 16 (by decide)
  simp only [BitVec.add_assoc, BitVec.ofNat_eq_ofNat, BitVec.reduceAdd] at first second third
  erw [shaArgs, first.read_store, second.read_store, third.read_store]

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
