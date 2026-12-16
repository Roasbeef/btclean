import BtcLean.Impl.ISA.X86.EvalCheckerHashEntry
import BtcLean.Impl.ISA.X86.VerifyUnlockCheckerBulk

/-!
  # Both signature copy paths reach x86-64 SignatureHash

  At +299 the checker publishes the copied vector, removes its final
  byte, loads the caller fields and pushes three words. The resulting
  state still contains both original vectors and the shortened copy.

  Checked claims:
  * The method register contains the full last signature byte.
  * The local vector contains precisely the original prefix.
  * The checker data, script and local key survive the call.
-/

namespace BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Span)
open BtcLean.Impl.ISA.RV64.EngineWitness (separate Segment)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word Keeps)
open Core.SequencePool (payload headers Earlier)
open Eval.Checker

set_option maxRecDepth 65536

variable {hash signature key : List UInt8} {ptr address array : Word} {m heap : Memory}
  {v u entry z request alloc setup stub back s t : State}

/-- The two stores to the vector endpoint and the three pushes fit
inside a 56-byte interval ending below the local result buffer. -/
theorem hashFrame {stop : Word} (h : Eval.Checker.AtHash permissions checkerSP 0x4800 stop s t) :
    Scan.Framed s.mem t.mem (checkerSP - 24) 56 := by
  rw [h.mem]
  intro a n gap
  have stack : DisjointRead (checkerSP - 8 - 8 - 8) 24 a n :=
    gap.storeField 0 24 (by decide)
  have localEnd : DisjointRead (checkerSP + 24) 8 a n :=
    gap.storeField 48 8 (by decide)
  exact (hashSaves_frame _ _ _ a n stack).trans (shortened_frame _ _ _ a n localEnd)

variable [supplied : Core.CallerMemory (BitVec 64)]

/-- At the linked hash entry the active script pointer, original
vectors and key copy accompany the checked method and shortened vector. -/
structure CalledHash (hash signature key : List UInt8) (ptr address array : Word)
    (method : UInt8) (z s t : State) : Prop where
  /-- The checker enters the mapped hash routine through its actual call. -/
  call : Eval.Checker.AtHash permissions checkerSP 0x4800 (payload 4 + word signature.length) s t
  /-- Both object fields and legacy arguments were present at the load. -/
  before : CheckerData hash signature key array ptr address s.mem
  /-- Both original vectors and the processed script survive at the target. -/
  memory : CheckerData hash signature key array ptr address t.mem
  /-- The ABI carries the same script object, local key, method and TLS. -/
  args : t.regs 6 = scriptCode ∧ t.regs 15 = checkerSP + 80 ∧
    t.regs 8 = method.toBitVec.zeroExtend 64 ∧ t.fsBase = 0x6000 ∧ t.directionFlag = false
  /-- The caller vector now excludes just the final method byte. -/
  shorter : Core.Output.Holds t.mem (checkerSP + 16) (payload 4)
    (payload 4 + word signature.length) signature.dropLast
  /-- All 65 possible local key bytes retain their post-copy values. -/
  localKey : ∀ i, i < 65 → t.mem (checkerSP + 80 + word i) = z.mem (checkerSP + 80 + word i)

/-- The measured nonempty copy enters SignatureHash with its full
last byte in R8 and its exact prefix in the local vector. -/
theorem SignatureTransfer.callHash {method : UInt8}
    (h : SignatureTransfer signature key ptr address array setup s)
    (ready : SignatureSetup hash signature key ptr address array z alloc setup)
    (size : hash.length = 20) (bound : signature.length ≤ 520)
    (last : signature.getLast? = some method) :
    ∃ t, CalledHash hash signature key ptr address array method z s t := by
  obtain ⟨der, rfl⟩ := List.getLast?_eq_some_iff.mp last
  obtain ⟨data, header, localKey⟩ := h.retains ready size bound
  obtain ⟨obj, script, version, keyAt⟩ := ready.args
  obtain ⟨top, bp, fs, _⟩ := ready.regs
  have final : der.length < (der ++ [method]).length := by simp
  have minus : payload 4 + word (der ++ [method]).length - 1 =
      payload 4 + word der.length := by
    rw [List.length_append, List.length_singleton, word, BitVec.ofNat_add, ← BitVec.add_assoc]
    exact BitVec.add_sub_cancel _ _
  have ne : s.regs 7 ≠ payload 4 + word (der ++ [method]).length := by
    rw [h.dst]
    intro eq
    have same := congrArg (fun p : Word => (p - payload 4).toNat) eq
    simp only [BitVec.sub_self, BitVec.add_comm (payload 4),
      BitVec.add_sub_cancel, word, BitVec.toNat_ofNat,
      Nat.mod_eq_of_lt (by omega : (der ++ [method]).length < 2 ^ 64)] at same
    omega
  have read : UserSpan permissions.readable
      (payload 4 + word (der ++ [method]).length - 1) 1 := by
    rw [minus]
    exact ready.space.1.2.1.field der.length 1 final
  have safe := ready.space.apart (survivorSpan (held (a := checkerSP + 24) (n := 8) (by decide)))
  have ex : UserSpan permissions.executable coreAMD64CheckECDSASignatureBase
      coreAMD64CheckECDSASignature.size := executable (by decide) (by decide +kernel)
  obtain ⟨t, call⟩ := Eval.Checker.enterHash
    (data.source.checker size).2.2.2 ex h.pc
    ((h.saved 4 (by decide)).trans top) ((h.saved 5 (by decide)).trans bp)
    ((h.saved 3 (by decide)).trans obj) ((h.saved 13 (by decide)).trans version)
    ((h.saved 12 (by decide)).trans ready.transfer.2.2.2) ne read
    (by rw [minus]; exact safe.flip.field der.length 1 final)
    (writable (by decide) (by decide)) (readable (by decide))
    (separate (by decide) (by decide) (by decide))
    (writable (by decide) (by decide)) (writable (by decide) (by decide))
    (writable (by decide) (by decide))
  have frame := hashFrame call
  have child : Scan.Framed s.mem t.mem findScratch 288 :=
    fun a n gap => frame a n (gap.storeField 40 56 (by decide))
  have byte := h.bytes der.length final
  simp only [List.getElem_append_right (Nat.le_refl der.length), Nat.sub_self,
    List.getElem_cons_zero] at byte
  have methodAt := call.args.1
  rw [minus, byte] at methodAt
  refine ⟨t, call, data, data.child child size bound,
    ⟨call.buffers.2.trans ((h.saved 14 (by decide)).trans script),
      call.saved.2.2.2.2.2.2.trans ((h.saved 15 (by decide)).trans keyAt),
      methodAt, call.saved.1.trans (h.tls.1.trans fs), call.path.direction.trans h.tls.2⟩,
    ?_, ?_⟩
  · rw [List.dropLast_concat]
    refine ⟨?_, ?_⟩
    · rw [call.mem]
      apply Core.Output.Header.after (m := shortened s.mem checkerSP
        (payload 4 + word (der ++ [method]).length))
      · have hi := (header.setFinish (payload 4 + word (der ++ [method]).length)).setFinish
          (payload 4 + word (der ++ [method]).length - 1)
        rw [← minus]
        exact hi
      intro i fit
      have gap : DisjointRead (checkerSP - 8 - 8 - 8) 24 (checkerSP + 16) 24 :=
        separate (by decide) (by decide) (by decide)
      exact hashSaves_frame _ _ _ _ _ (gap.field i 8 fit)
    intro i hi
    have gap := ready.space.apart
      (survivorSpan (held (a := checkerSP - 24) (n := 56) (by decide)))
    rw [frame.byte gap.flip (hi.trans final), h.bytes i (hi.trans final),
      List.getElem_append_left hi]
  intro i hi
  have gap : DisjointRead (checkerSP - 24) 56 (checkerSP + 80) 65 :=
    separate (by decide) (by decide) (by decide)
  exact (frame.byte gap hi).trans (localKey i hi)

end BtcLean.Impl.ISA.X86.Verify.SequencePool.KeyHash
