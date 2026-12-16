import BtcLean.Impl.ISA.X86.EngineWitnessSigningStreamFrame

/-!
  # The SHA writer extends its measured stream

  Checked claims:
  * The writer model yields a concrete response for every
    scratch choice and appends precisely the received bytes.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead storeLE readLE_store64)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (old live window separate outside interval)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.RV64 (Span Permissions)
open BtcLean.Impl.ISA.RV64.NewEngine (Loaded)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {body : TxBody} {i n : Nat} {method : UInt8} {ptr : Word} {code : List UInt8}
  {m heap scratch first second third fourth : Memory}
  {s t u v a b c d e f g j k x y z : State} {p : Permissions}

variable {tx : Tx} {hash sig : List UInt8} {w : State}
  {input : TxIn} {signature key : Script.Token}

open BtcLean.Impl.ISA.SerializerChannel (buffer)
open BtcLean.Serialize

variable {q r : State} {link : Word} {prior payload : List UInt8}


/-- Both stack regions stay below the entire digest record,
so the new stream is preserved even across arbitrary scratch. -/
theorem ShaWriteRequest.update (req : ShaWriteRequest p link prior payload s)
    (scratch : Memory) :
    ShaStream.At (streamMemory scratch s) (s.regs 0) (prior ++ payload) := by
  have bound := req.bound
  have high : 0x9000 ≤ hashPtr.toNat := by decide
  have top : (s.regs 4 + 8).toNat = (s.regs 4).toNat + 8 :=
    BitVec.toNat_add_of_lt (by change (s.regs 4).toNat + 8 < 2 ^ 64; omega)
  have upper : DisjointRead (s.regs 4 + 8) 32 (s.regs 0) 120 := by
    rw [req.receiver]
    exact RV64.EngineWitness.separate (by omega) (by decide) (.inl (by omega))
  have lower : DisjointRead 0x7000 (shaScratch (s.regs 4)) (s.regs 0) 120 := by
    rw [req.receiver]
    have fits : (0x7000 : Word).toNat + shaScratch (s.regs 4) ≤ 0x9000 := by
      change 0x7000 + ((s.regs 4).toNat - 0x7000) ≤ _
      omega
    exact RV64.EngineWitness.separate (le_trans fits (by decide)) (by decide)
      (.inl (le_trans fits high))
  have next := req.input.write req.fits req.argument
  exact (next.after (streamSpills_frame s _) upper).after (clobber_frame _ _ _) lower

/-- The measured SHA service resumes the caller without changing
its source. Its stream is the prefix followed by the actual slice. -/
structure ShaWriteGrant (scratch : Memory) (link : Word) (prior payload : List UInt8)
    (s t : State) : Prop where
  /-- The guarded reply is applied to the actual reached state. -/
  reply : streamReply link scratch s = some t
  /-- The response returns to the original caller. -/
  pc : t.pc = link
  /-- The popped word and the preserved caller registers match the ABI. -/
  caller : t.regs 4 = s.regs 4 + 8 ∧ t.regs 5 = s.regs 5 ∧ t.regs 14 = s.regs 14 ∧
    t.fsBase = s.fsBase ∧ t.regs 46 = s.regs 46 ∧ t.regs 47 = s.regs 47
  /-- The entire requested count is returned with a nil error pair. -/
  result : t.regs 0 = s.regs 1 ∧ t.regs 3 = 0 ∧ t.regs 1 = 0
  /-- Only the designated callee stack, spills and digest object can change. -/
  frame : StreamFrame s.mem t.mem (s.regs 4) (s.regs 0)
  /-- The source remains readable with its original contents. -/
  source : ShaReply.argument t.mem (s.regs 3) (s.regs 1) = payload
  /-- The measured digest state represents precisely the new stream. -/
  stream : ShaStream.At t.mem (s.regs 0) (prior ++ payload)

/-- Every valid request has a concrete response for any private
callee stack and retains the post-write source and stream. -/
theorem ShaWriteRequest.grant (req : ShaWriteRequest p link prior payload s)
    (scratch : Memory) :
    ∃ t, ShaWriteGrant scratch link prior payload s t := by
  have frame := streamMemory_frame scratch s
  have mem : (streamResult scratch s).mem = streamMemory scratch s := by
    dsimp only [streamResult]
  refine ⟨streamResult scratch s, req.accept scratch, req.saved,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl⟩,
    ?_, ?_, ?_⟩
  all_goals rw [mem]
  exacts [frame, req.source frame, req.update scratch]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
