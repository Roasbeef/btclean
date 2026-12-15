import BtcLean.Impl.ISA.X86.EngineWitnessFindRequest

/-!
  # The two saved caller frames and original input words

  Checked claims:
  * The allocator request uses capacity 25 and an empty initial slice.
  * Lower-stack changes and zeroing the new result leave the saved
    slice arguments, both frame pointers and both links intact.
-/

namespace BtcLean.Impl.ISA.X86.EngineWitness.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.RV64.EngineWitness (Segment old live window separate outside initial)
open BtcLean.Impl.ISA.X86.NewEngine BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.Spend

set_option maxRecDepth 32768

open BtcLean.Impl.ISA.RV64.NewEngine (Loaded SliceAt)

variable {i count : Nat} {sig h : List UInt8} {signature key : Script.Token}

variable {v out : State} {m : Memory}

open BtcLean.Impl.Btcd.RiscV (storeLE readLE_store64)
open BtcLean.Impl.ISA.Scan (Framed)

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)

variable {z s t u w y result : State} {left right heap : Memory}

variable {body : TxBody} {input : TxIn}

variable {method : UInt8} {b d q r a c p e : State} {scratch temp : Memory}
open BtcLean.Impl.ISA.RV64.EngineWitness (low interval)
open BtcLean.Impl.ISA.RV64 (Span)

variable {x j l k g o : State} {sp ptr ra : Word} {n : Nat}

variable {dest z1 z2 z3 : State} {bytes : List UInt8}

variable {f v1 v2 : State} {idx cut : Nat} {output : List UInt8} {changed : Bool}

/-- The checked saves and CALL preserve all reads outside the active frame. -/
theorem FindRequest.frame (ask : FindRequest z3 a) : Framed z3.mem a.mem findSP 176 := by
  rw [ask.mem]
  exact findSaved_frame

/-- All original mapped images, scripts and transaction reads survive the request. -/
theorem FindRequest.kept (ask : FindRequest z3 a) :
    Core.Heap.Preserved live old 296 z3.mem a.mem :=
  fun _ _ held gap => ask.frame _ _ (outside (by decide) (by decide) held gap)

/-- For any independent allocator stack, the actual zero-length request
returns a new buffer large enough for the original program. -/
theorem FindRequest.grant (ask : FindRequest z3 a)
    (find : PatternFind j h bytes z2 z3) (scratch : Memory) :
    ∃ b, BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) scratch a b := by
  have guard := (ask.kept _ _ (low (by decide))
    (separate (by decide) (by decide) (by decide))).trans find.guard
  exact grantBuffer (find.code.after ask.kept) ask.pc ask.caller.1
    (by rw [ask.mem, findSaved, readLE_store64]) ask.caller.2.2.1 guard
    (by decide) (by decide) ask.args.1 ask.args.2.1
    (.inr ⟨rfl, by rw [ask.args.2.2]; rfl⟩) scratch

/-- The two enclosing links and frame pointers and the five words
used for scanning still occupy their original stack slots. -/
def FindSlots (n : Nat) (m : Memory) : Prop :=
  readLE m (findSP + 120) 8 = patternSP + 56 ∧
  readLE m patternSP 8 = btcdAMD64RemoveSignatureBase + 77 ∧
  readLE m (patternSP + 56) 8 = removalSP + 160 ∧
  readLE m removalSP 8 = btcdAMD64BaseSigVerifierVerifyBase + 69 ∧
  readLE m (findSP + 136) 8 = 0x9000 ∧
  readLE m (findSP + 144) 8 = 25 ∧ readLE m (findSP + 152) 8 = 25 ∧
  readLE m (findSP + 160) 8 = patternPtr ∧ readLE m (findSP + 168) 8 = word n

/-- The allocator preserves the actual saves, including the full
pattern width and all three script words in their ABI slots. -/
theorem FindRequest.slots (ask : FindRequest z3 a)
    (answer : BufferGrant findSP deletedPtr (btcdAMD64FindAndDeleteBase + 101) scratch a b)
    (find : PatternFind j h bytes z2 z3) (out : PatternOutput j bytes z1 z2) :
    FindSlots (Script.pushEncoding bytes).length b.mem := by
  have protectedWord (p : Word) (floor : findSP.toNat ≤ p.toNat)
      (ceil : p.toNat + 8 ≤ deletedPtr.toNat) :
      readLE b.mem p 8 = readLE a.mem p 8 :=
    answer.keeps.read (bufferCaller (by decide) floor ceil)
  have helper : readLE z3.mem (patternSP + 56) 8 = removalSP + 160 := by
    rw [find.mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      out.helper]
  have outer : readLE z3.mem removalSP 8 = btcdAMD64BaseSigVerifierVerifyBase + 69 := by
    rw [find.mem, DisjointRead.read_store (separate (by decide) (by decide) (by decide)),
      out.outer]
  unfold FindSlots
  simp (disch := decide) only [protectedWord]
  rw [ask.mem]
  simp (disch := exact separate (by decide) (by decide) (by decide)) only
    [findSaved, findSpills, findStartSaved, DisjointRead.read_store, readLE_store64,
      find.link, find.caller.2.1, helper, outer, find.program.1, find.program.2.1,
      find.program.2.2, find.pattern.1, find.pattern.2.1, and_self]

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
