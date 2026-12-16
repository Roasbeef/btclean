import BtcLean.Impl.ISA.RV64.EngineWitnessSigningStreamRequest

/-!
  # A scoped RV64 SHA writer response

  Checked claims:
  * The pending count controls the fourth spill.
  * The measured digest and source determine the update and return.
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

open BtcLean.Impl.ISA.SerializerChannel (buffer)

open BtcLean.Serialize

variable {link : Word} {prior payload : List UInt8}

/-- The writer saves source, receiver and length. A nonempty block
also takes the path that spills the incoming capacity. -/
def streamSpills (s : State) (m : Memory) : Memory :=
  let sp := s.regs 2
  let a := storeLE 8 m (sp + 16) (s.regs 11)
  let b := storeLE 8 (storeLE 8 a (sp + 8) (s.regs 10)) (sp + 24) (s.regs 12)
  if readLE s.mem (s.regs 10 + 96) 8 = 0 then b else storeLE 8 b (sp + 32) (s.regs 13)

/-- The writer may use arbitrary private stack bytes below the incoming link. -/
def streamPrivate (sp : Word) (scratch m : Memory) : Memory :=
  fun x => if (x - 0x7000).toNat < sp.toNat - 0x7000 then scratch x else m x

/-- The modeled primitive uses only the measured source and incoming state.
This representative keeps unused block bytes unchanged. -/
def streamMemory (scratch : Memory) (s : State) : Memory :=
  let update := ShaStream.write s.mem (s.regs 10) (s.regs 11) (s.regs 12)
  streamPrivate (s.regs 2) scratch (streamSpills s update)

/-- Return the slice length in x10 and a nil error in x11 and x12.
The stack, platform and goroutine registers are retained. -/
def streamResult (scratch : Memory) (s : State) : State :=
  let regs := fun j => match j with
    | 0 | 11 | 12 => 0
    | 2 | 3 | 4 | 27 => s.regs j
    | 10 => s.regs 12
    | _ => 0xdead
  ⟨s.regs 1, regs, streamMemory scratch s⟩

/-- The no-growth SHA-256 service checks the real entry, link,
guard, receiver, selector, both counts and incoming slice bound. -/
def streamReply (link : Word) (scratch : Memory) (s : State) : Option State :=
  if s.pc = btcdRV64ShaWriteBase ∧ s.regs 1 = link ∧ s.regs 27 = 0x6000 ∧
      (readLE s.mem (s.regs 27 + 16) 8).toNat < (s.regs 2).toNat ∧
      s.regs 10 = hashPtr ∧ s.mem (s.regs 10 + 112) = 0 ∧
      (readLE s.mem (s.regs 10 + 96) 8).toNat < 64 ∧
      (s.regs 12).toNat ≤ (s.regs 13).toNat ∧
      (readLE s.mem (s.regs 10 + 104) 8).toNat + (s.regs 12).toNat < 2 ^ 64 then
    some (streamResult scratch s)
  else none

/-- A valid stream request satisfies each guard in the response. -/
theorem ShaWriteRequest.accept
    {accesses : Permissions} (req : ShaWriteRequest link prior payload s accesses)
    (scratch : Memory) :
    streamReply link scratch s = some (streamResult scratch s) := by
  have length := congrArg List.length req.argument
  simp only [ShaReply.argument, List.length_ofFn] at length
  refine ite_eq_left ⟨req.pc, req.returnPC, req.thread, ?_, req.receiver, req.input.variant,
    ?_, req.count, ?_⟩
  · rw [req.guard]
    exact Nat.lt_of_lt_of_le (by decide) req.room
  · have short := Sha256.pending_lt prior
    rw [req.input.used, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    exact short
  rw [req.input.total, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt req.input.bound, length]
  exact req.fits

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
