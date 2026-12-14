import BtcLean.Impl.ISA.RV64.VerifyPushEntry
import BtcLean.Impl.ISA.RV64.EvalPayloadPairReturn

/-!
  # Two copied payloads at the RV64 locking-script return

  The interpreter has already released the reader and the
  old singleton header. The verifier owns a 48-byte array
  and the two independent payloads stored in that array.

  Checked claims:
  * Both items and the array have separate, nonwrapping storage.
  * At reader cleanup the released allocation has the larger capacity.
  * The live code and protected caller reads survive both insertions,
    the reader release and the checked interpreter return.
-/

namespace BtcLean.Impl.ISA.RV64.Verify

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Core BtcLean.Impl.ISA.EvalImages BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open Eval.Payload (withBuffer)

set_option maxRecDepth 65536

variable {p : Permissions} {live remaining : Word → Prop} {response : State → Option State}
  {base eval bias fn move sp low guard canary data stop ptr dest array addr a : Word}
  {m : Memory} {r regs : Nat → Word} {s t u : State} {n k : Nat}
  {op next : UInt8} {token item : Script.Token} {tail rest bytes payload : List UInt8}

/-- Both pushes execute in a single call, including the reached
reader release and the return to the original verifier. -/
def PairPushed (p : Permissions) (live : Word → Prop) (response : State → Option State)
    (eval move sp ptr dest array addr : Word) (bytes payload : List UInt8) (s t : State) : Prop :=
  (∃ v back before,
    Eval.Payload.ReachedPair p live response eval move (child sp) ptr dest array addr
      bytes.length payload.length s v ∧
    Eval.Payload.ViaDelete p
      (Eval.Payload.retainedPair live (child sp) ptr array addr bytes.length payload.length)
      response eval (child sp) dest (max bytes.length payload.length) v back ∧
    CheckedTrace p back before ∧ (∃ width, fetch before = some (.jalr 0 1 0, width)) ∧
    CheckedStep p before t) ∧
  Eval.Payload.PairSuccess live s.regs (child sp) ptr array addr bytes payload s.mem t

/-- The first payload, new array and second payload are separate
allocations outside the caller's protected memory. -/
theorem PairPushed.allocations
    (run : PairPushed p live response eval move sp ptr dest array addr bytes payload s t) :
    Heap.Fresh live p.readable p.writable 0 0 ptr bytes.length ∧
    Heap.Fresh (withBuffer live ptr bytes.length) p.readable p.writable 0 0 array 48 ∧
    Heap.Fresh (withBuffer (withBuffer live ptr bytes.length) array 48)
      p.readable p.writable 0 0 addr payload.length := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, first, _, larger, second⟩, _⟩ := run.1
  exact ⟨first, Eval.Payload.freshPrior larger fun _ h => .inl (.inl h),
    Eval.Payload.freshPrior second fun _ h => h.imp_left (fun hx => .inl (.inl hx))⟩

/-- The reached reader release used the maximum payload length
and the full reader allocation was outside the retained set. -/
theorem PairPushed.reader
    (run : PairPushed p live response eval move sp ptr dest array addr bytes payload s t)
    (frame : Span live (child sp + -112) 112) :
    let cap := max bytes.length payload.length
    Heap.Fresh (withBuffer live ptr bytes.length) p.readable p.writable 0 0 dest cap ∧
    Span (fun x => ¬Eval.Payload.retainedPair live (child sp) ptr array addr
      bytes.length payload.length x) dest cap := by
  obtain ⟨_, _, _, ⟨_, _, _, _, _, _, _, first, reader, larger, second⟩, _⟩ := run.1
  exact ⟨reader, (Eval.Payload.pairStorage frame first reader larger second).2.2.2⟩

/-- Live executable code survives the checked calls and return. -/
theorem PairPushed.mapped {code : Array (BitVec 8)}
    (run : PairPushed p live response eval move sp ptr dest array addr bytes payload s t)
    (write : Span p.writable (child sp + -112) 112)
    (image : Text.Mapped a code s.mem) (ex : TextAccess p a code.size)
    (span : Span live a code.size) : Text.Mapped a code t.mem := by
  obtain ⟨_, _, _, ⟨_, _, _, _, start, trace, append, _⟩,
    ⟨_, ask, _, abi⟩, path, _, step⟩ := run.1
  have loaded := append.mapped (start.mapped trace image ex span) ex
    (Eval.Payload.appendPrior _ _ _ _ span)
  have protectedCode := Eval.Payload.pairPrior ptr array addr bytes.length payload.length span
    (Eval.writableApart write ex.2)
  exact CheckedTrace.mapped (path.tail step)
    (abi.2.2.mapped protectedCode (ask.1.mapped loaded ex.2)) ex.2

/-- The interpreter's nested calls occupy the upper 112 bytes of
the verifier's 144-byte reserved child area. -/
theorem PairPushed.effects
    (run : PairPushed p live response eval move sp ptr dest array addr bytes payload s t)
    (stack : child sp = low + 144) :
    Eval.Numeric.Effects live s.regs low (child sp) s.mem t.mem := by
  obtain ⟨_, _, _, _, _, _, _, effects⟩ := run
  intro x n span gap
  apply effects x n span
  rw [Eval.Numeric.readerBase stack]
  exact gap.storeField 32 112 (by decide)

/-- Every protected read outside both caller frames and the
optional status field still sees the original verifier input. -/
theorem PairPushed.read
    (run : PairPushed p live response eval move sp ptr dest array addr bytes payload s t)
    (call : EvalCall base sp guard r 328 (r 11) 344 s)
    (stack : child sp = low + 144) (safe : Protected live sp low (r 15) a n) :
    readLE t.mem a n = readLE s.mem a n := by
  obtain ⟨_, _, dst, _, _, _, _, record, status, _⟩ := call
  have fields : Fields sp (r 15) s.regs := ⟨.inr record, status⟩
  apply Eq.trans _ (Eval.result_read _ (fields.outside safe.2.2))
  apply run.effects stack _ _ safe.1 safe.2.1 safe.2.2.2.1
  rw [dst]
  exact safe.2.2.1.storeField 56 24 (by decide)

end BtcLean.Impl.ISA.RV64.Verify
