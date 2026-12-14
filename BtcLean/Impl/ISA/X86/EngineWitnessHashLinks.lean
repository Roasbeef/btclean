import BtcLean.Impl.ISA.X86.EngineWitnessHashKept

/-!
  # All outer x86-64 return links live across HASH160

  Checked claims:
  * The actual dispatch and handler establish the saved receiver,
    frame pointers and return links.
  * The frame preserved by the hash sequence covers all these slots.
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

open BtcLean.Impl.ISA.RV64.EngineWitness (prior priorSpan)
variable {heap : Memory}

/-- The dispatcher, opcode and Step links and the restored handler
arguments needed to resume the calling interpreter. -/
structure HashLinks (heap : Memory) : Prop where
  /-- The opcode handler restores the dispatcher's base pointer. -/
  base : readLE heap (hashFrame + 392) 8 = child old + 32
  /-- The opcode handler returns to dispatchOpcode. -/
  link : readLE heap (hashFrame + 400) 8 = btcdAMD64DispatchOpcodeBase + 2437
  /-- The VM argument came from the original caller. -/
  vm : readLE heap (hashFrame + 440) 8 = window 0
  /-- The dispatcher's base pointer restores the opcode frame. -/
  caller : readLE heap (child old + 32) 8 = child old + 112
  /-- The dispatcher returns to executeOpcode. -/
  opcode : readLE heap (child old + 40) 8 = btcdAMD64ExecuteOpcodeBase + 624
  /-- The opcode base pointer restores the Step frame. -/
  frame : readLE heap (child old + 112) 8 = child old + 368
  /-- The opcode method returns to the depth check in Step. -/
  step : readLE heap (child old + 120) 8 = btcdAMD64EngineStepBase + 331
  /-- The Step caller retains its original address and saved receiver. -/
  saved : SavedCalls heap (child old) (window 0) 0x7318 0x5000

/-- The checked OP_HASH160 call and pop leave these slots live at
the newobject request. The earlier Step supplies the outer links. -/
theorem RequestAt.links (req : RequestAt m i sig h signature key v out) :
    HashLinks out.mem := by
  obtain ⟨start, new, _, _, _, link, vm, _⟩ := req
  obtain ⟨_, _, _, _, _, _, _, path, _⟩ := start
  obtain ⟨_, w, _, _, check, _, call⟩ := path
  obtain ⟨_, _, _, _, prior, _⟩ := new.saved frameApart
  have gap : DisjointRead (child old) 440 (window 0) 440 :=
    separate (by decide) (by decide) (by decide)
  have stack : DisjointRead hashFrame 448 (child old) 440 :=
    separate (by decide) (by decide) (by decide)
  have same {a : Word} {n : Nat} (lo : DisjointRead hashFrame 448 a n)
      (hi : DisjointRead (window 0) 440 a n) : readLE out.mem a n = readLE w.mem a n := by
    rw [new.keep lo (hi.storeField 296 8 (by decide)), call.memory]
    exact (lo.storeField 400 8 (by decide)).read_store _ _
  obtain ⟨fp, dest, bp, endAt⟩ := check.links gap
  have slot (off : Nat) (fits : off + 8 ≤ 440) :=
    same (stack.field off 8 fits) (gap.flip.field off 8 fits)
  refine ⟨prior.trans call.bp, link, vm, (slot 32 (by decide)).trans fp,
    (slot 40 (by decide)).trans dest, (slot 112 (by decide)).trans bp,
    (slot 120 (by decide)).trans endAt, ?_⟩
  apply check.saved.keep
  intro off fit
  exact same ((stack.field 368 72 (by decide)).field off 8 fit)
    ((gap.flip.field 368 72 (by decide)).field off 8 fit)

/-- Any reads that survive the hash frame and digest allocation
suffice to restore every outer link. -/
theorem HashLinks.keep (before : HashLinks m)
    (hold : ∀ a n, RV64.Span (prior 0) a n → DisjointRead 0x7000 hashScratch a n →
      readLE heap a n = readLE m a n) :
    HashLinks heap := by
  have low (a : Word) (fits : a.toNat + 8 ≤ (window 0).toNat)
      (gap : 0x7000 + hashScratch ≤ a.toNat) :=
    hold a 8 (priorSpan fits) (separate (by decide) (fits.trans (by decide)) (.inl gap))
  have upper : DisjointRead 0x7000 hashScratch (child old + 368) 72 :=
    separate (by decide) (by decide) (by decide)
  have zone : RV64.Span (prior 0) (child old + 368) 72 := priorSpan (by decide)
  exact ⟨(low _ (by decide) (by decide)).trans before.base,
    (low _ (by decide) (by decide)).trans before.link,
    (low _ (by decide) (by decide)).trans before.vm,
    (low _ (by decide) (by decide)).trans before.caller,
    (low _ (by decide) (by decide)).trans before.opcode,
    (low _ (by decide) (by decide)).trans before.frame,
    (low _ (by decide) (by decide)).trans before.step,
    before.saved.keep (fun i h => hold _ _ (zone.field i 8 h) (upper.field i 8 h))⟩

/-- The actual hash sequence preserves all links above its private frame. -/
theorem HashLinks.afterHash (before : HashLinks m) (hold : DigestKept m heap) :
    HashLinks heap :=
  before.keep fun x n held => hold x n (held.mono fun _ h =>
    lt_of_lt_of_le h (by decide : (window 0).toNat ≤ (window 4).toNat))

end BtcLean.Impl.ISA.X86.EngineWitness.KeyHash
