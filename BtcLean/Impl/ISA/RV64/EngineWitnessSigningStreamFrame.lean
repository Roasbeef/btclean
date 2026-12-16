import BtcLean.Impl.ISA.RV64.EngineWitnessSigningStreamReply

/-!
  # The measured SHA writer memory footprint on RV64

  Checked claims:
  * The three affected regions are private stack, the caller spills and the digest.
  * Only the incoming source bytes extend the stream and they stay unchanged.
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

/-- A read survives if it avoids the private stack, possible argument
spills and the 120-byte hash record. -/
def StreamFrame (m heap : Memory) (sp receiver : Word) : Prop :=
  ∀ x n, DisjointRead 0x7000 (sp.toNat - 0x7000) x n →
    DisjointRead (sp + 8) 32 x n → DisjointRead receiver 120 x n →
    readLE heap x n = readLE m x n

/-- The private scratch span stops below the caller's own link. -/
theorem streamPrivate_frame (sp : Word) (scratch m : Memory) :
    Framed m (streamPrivate sp scratch m) 0x7000 (sp.toNat - 0x7000) := by
  intro x n gap
  induction n with
  | zero => simp only [readLE]
  | succ n ih =>
    rw [readLE, readLE, ih (fun k hk => gap k (by omega))]
    simp only [streamPrivate, ite_eq_right (Nat.not_lt.mpr (gap n (by omega)))]

/-- The spill interval covers both the empty and the occupied block branches. -/
theorem streamSpills_frame (s : State) (m : Memory) :
    Framed m (streamSpills s m) (s.regs 2 + 8) 32 := by
  intro a n gap
  have slot (off : Nat) (fit : off + 8 ≤ 32) :
      DisjointRead (s.regs 2 + word (8 + off)) 8 a n := by
    rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact gap.storeField off 8 fit
  dsimp only [streamSpills]
  split
  · erw [(slot 16 (by decide)).read_store, (slot 0 (by decide)).read_store,
      (slot 8 (by decide)).read_store]
  erw [(slot 24 (by decide)).read_store, (slot 16 (by decide)).read_store,
    (slot 0 (by decide)).read_store, (slot 8 (by decide)).read_store]

/-- Every modeled writer response changes only the three permitted regions. -/
theorem streamMemory_frame (scratch : Memory) (s : State) :
    StreamFrame s.mem (streamMemory scratch s) (s.regs 2) (s.regs 10) := by
  intro a n lower upper record
  rw [streamMemory, streamPrivate_frame _ _ _ _ _ lower, streamSpills_frame _ _ _ _ upper,
    ShaStream.write_frame _ _ _ _ _ _ record]

/-- The same source pointer and length still select the transmitted bytes. -/
theorem ShaWriteRequest.source
    {accesses : Permissions} (req : ShaWriteRequest link prior payload s accesses)
    (frame : StreamFrame s.mem heap (s.regs 2) (s.regs 10)) :
    ShaReply.argument heap (s.regs 11) (s.regs 12) = payload := by
  rw [← req.argument, ShaReply.argument, ShaReply.argument]
  apply congrArg List.ofFn
  funext j
  have eq := frame _ _ (req.lower.field j.val 1 (by omega))
    (req.upper.field j.val 1 (by omega))
    (req.receiver.symm ▸ req.separate.field j.val 1 (by omega))
  rw [readByte, readByte] at eq
  exact congrArg UInt8.ofBitVec (by
    simpa [BitVec.zeroExtend, BitVec.truncate] using congrArg (BitVec.truncate 8) eq)

/-- The exact receiver represents the prior message followed by the
measured payload, regardless of the private stack bytes. -/
theorem ShaWriteRequest.update
    {accesses : Permissions} (req : ShaWriteRequest link prior payload s accesses)
    (scratch : Memory) :
    ShaStream.At (streamMemory scratch s) (s.regs 10) (prior ++ payload) := by
  have bound := req.bound
  have high : 0x9000 ≤ hashPtr.toNat := by decide
  have top : (s.regs 2 + 8).toNat = (s.regs 2).toNat + 8 :=
    BitVec.toNat_add_of_lt (by change (s.regs 2).toNat + 8 < 2 ^ 64; omega)
  have upper : DisjointRead (s.regs 2 + 8) 32 (s.regs 10) 120 := by
    rw [req.receiver]
    exact EngineWitness.separate (by omega) (by decide) (.inl (by omega))
  have lower : DisjointRead 0x7000 ((s.regs 2).toNat - 0x7000) (s.regs 10) 120 := by
    rw [req.receiver]
    have lo : (0x7000 : Word).toNat = 0x7000 := by decide
    exact EngineWitness.separate (by omega) (by decide) (.inl (by omega))
  have next := req.input.write req.fits req.argument
  exact (next.after (streamSpills_frame s _) upper).after (streamPrivate_frame _ _ _) lower

end BtcLean.Impl.ISA.RV64.EngineWitness.KeyHash
