import BtcLean.Impl.ISA.RV64.BaseVerifyAnswer
import BtcLean.Impl.ISA.RV64.MultisigHashSite
import BtcLean.Impl.ISA.RV64.OpCheckSigPops
import BtcLean.Impl.ISA.RV64.SegwitNested
import BtcLean.Impl.ISA.RV64.SigCacheChecks
import BtcLean.Impl.ISA.TaprootVerifier

/-!
  # The signature check of btcd's RV64 opcodeCheckMultiSig

  The opcode puts the key, the signature and the digest into a record in its
  frame. Then it calls CheckSignature with the signature cache of the engine.

  Checked claims:
  * From the call to its return, the opcode receives the ECDSA verdict, and
    only the argument slots and unused memory change.
-/

namespace BtcLean.Impl.ISA.RV64.Multisig

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.Multisig (Call Item Seen)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.WitnessVerify (EcdsaCode EcdsaRecord)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Taproot (Among)
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V : Service} {I : Word → Prop}
  {sp link msgAt : Word} {depth : Nat} {c : Call} {cur : SigParse.Cursor} {index e : Nat}
  {flags : Script.Flags} {script msg : List UInt8} {start m : Memory} {s : State} {key sig : Item}

/-- The words of the record. -/
def recordWords (key sig : Item) (msgAt : Word) : List (Nat × Word) :=
  [(416, 0), (424, key.ptr), (432, word key.bytes.length), (440, word key.cap), (448, sig.ptr),
    (456, word (sig.bytes.length - 1)), (464, word sig.cap), (472, sig.ptr),
    (480, word (sig.bytes.length - 1)), (488, word sig.cap), (496, msgAt), (504, 32), (512, 32)]

/-- A shorter slice of an item. -/
theorem drop_last (at_ : sig.At p I start) :
    Span (Seen p I) sig.ptr sig.bytes.dropLast.length ∧
      ∀ i (hi : i < sig.bytes.dropLast.length),
        start (sig.ptr + word i) = sig.bytes.dropLast[i].toBitVec := by
  have less : sig.bytes.dropLast.length ≤ sig.bytes.length := by
    rw [List.length_dropLast]
    omega
  exact ⟨⟨at_.1.1.trans' (by omega), fun i hi => at_.1.2 i (by omega)⟩, fun i hi => by
    rw [List.getElem_dropLast]
    exact at_.2.1 i (by omega)⟩

/-- The record in the frame is one for CheckSignature. It names its signature
again as the one for the cache. -/
private theorem record_at (f : GoFrame p H ⟨sp, depth, 648⟩ c.thread I start m)
    (record : FrameWords m sp (recordWords key sig msgAt)) (keyAt : key.At p I start)
    (sigAt : sig.At p I start) (size : msg.length = 32) (stored : Deletion.Stored msgAt msg m)
    (source : Source p H ⟨sp, depth, 648⟩ m msgAt 32) :
    let P : Word → Prop := fun x => p.readable x ∧ Among I [(sp + word 416, 104), (msgAt, 32)] x
    EcdsaRecord P m (sp + word 416) key.bytes sig.bytes.dropLast msg ∧
      SliceAt P m (sp + word 416 + 56) sig.bytes.dropLast := by
  intro P
  have high := (f.held.base f.held.write).1
  have lined := f.aligned
  dsimp only at high lined
  have at_ {off : Nat} {v : Word}
      (found : (recordWords key sig msgAt).lookup (416 + off) = some v) :
      readLE m (sp + word 416 + word off) 8 = v := by
    rw [BitVec.add_assoc, show word 416 + word off = word (416 + off) from
      (BitVec.ofNat_add _ _).symm]
    exact record.get found
  have small {n : Nat} (lt : n < 2 ^ 63) : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have slice {off cap : Nat} {ptr : Word} {bs : List UInt8}
      (ptrAt : readLE m (sp + word 416 + word off) 8 = ptr)
      (sizeAt : readLE m (sp + word 416 + word (off + 8)) 8 = word bs.length)
      (capAt : readLE m (sp + word 416 + word (off + 16)) 8 = word cap)
      (fits : bs.length ≤ cap ∧ cap < 2 ^ 63) (span : Span P ptr bs.length)
      (bytes : Deletion.Stored ptr bs m) : SliceAt P m (sp + word 416 + word off) bs := by
    have split (n : Nat) : sp + word 416 + word (off + n) = sp + word 416 + word off + word n := by
      rw [show word (off + n) = word off + word n from BitVec.ofNat_add _ _, ← BitVec.add_assoc]
    rw [split] at sizeAt capAt
    refine ⟨sizeAt, ?_, ptrAt.symm ▸ span, ptrAt.symm ▸ ShaReply.reads rfl (by omega) bytes⟩
    rw [show readLE m (sp + word 416 + word off + 16) 8 = _ from capAt, small fits.2]
    exact fits.1
  have input {b : Word} {n : Nat} (h : Span (Seen p I) b n) : Span P b n :=
    h.mono fun _ h => ⟨h.1, .inl h.2⟩
  have der := drop_last sigAt
  have less : sig.bytes.dropLast.length = sig.bytes.length - 1 := List.length_dropLast
  have derFits : sig.bytes.dropLast.length ≤ sig.cap ∧ sig.cap < 2 ^ 63 := by
    have := sigAt.2.2.2
    omega
  have derNow : Deletion.Stored sig.ptr sig.bytes.dropLast m := fun i hi =>
    (f.same _ (der.1.2 i hi).2).trans (der.2 i hi)
  refine ⟨?_, slice (off := 56) (at_ rfl) (by rw [less]; exact at_ rfl) (at_ rfl) derFits
    (input der.1) derNow⟩
  exact {
    aligned := by
      rw [BitVec.toNat_add, word, BitVec.toNat_ofNat]
      omega
    span := Among.span (r := (sp + word 416, 104))
      (f.held.high f.held.read (show 416 + 104 ≤ 648 by decide)) (by simp)
    kind := by
      have := congrArg (BitVec.truncate 8) (at_ (off := 0) (v := 0) rfl)
      rw [show sp + word 416 + word 0 = sp + word 416 from BitVec.add_zero _] at this
      simpa [readLE] using this
    key := slice (off := 8) (at_ rfl) (at_ rfl) (at_ rfl) keyAt.2.2.2 (input keyAt.1)
      (item_now f keyAt)
    der := slice (off := 32) (at_ rfl) (by rw [less]; exact at_ rfl) (at_ rfl) derFits
      (input der.1) derNow
    hash := slice (off := 80) (cap := 32) (at_ rfl) (by rw [size]; exact at_ rfl) (at_ rfl)
      (by rw [size]; decide)
      (by rw [size]; exact Among.span (r := (msgAt, 32)) source.1 (by simp)) stored
    caps := by
      refine ⟨?_, ?_, ?_⟩
      · rw [show readLE m (sp + word 416 + 24) 8 = _ from at_ (off := 24) rfl,
          small keyAt.2.2.2.2]
        exact keyAt.2.2.2.2
      · rw [show readLE m (sp + word 416 + 48) 8 = _ from at_ (off := 48) rfl, small derFits.2]
        exact derFits.2
      rw [show readLE m (sp + word 416 + 96) 8 = _ from at_ (off := 96) rfl]
      decide }

/-- Every run from CheckSignature returns the ECDSA verdict for the record. -/
theorem check_run (env : Env p S V I c cur index flags script start)
    (frame : Frame H S V e ⟨sp, depth, 648⟩ c cur script)
    (f : GoFrame p H ⟨sp, depth, 648⟩ c.thread I start s.mem)
    (pc : s.pc = btcdRV64CheckSignatureBase) (back : s.regs 1 = link)
    (even : link &&& ~~~1 = link) (stack : s.regs 2 = sp) (thread : s.regs 27 = c.thread)
    (cache : s.regs 10 = readLE start (c.vm + 88) 8) (arg : s.regs 11 = sp + 416)
    (record : FrameWords s.mem sp (recordWords key sig msgAt)) (keyAt : key.At p I start)
    (parsed : key.bytes.length ≠ 32) (sigAt : sig.At p I start) (size : msg.length = 32)
    (stored : Deletion.Stored msgAt msg s.mem)
    (source : Source p H ⟨sp, depth, 648⟩ s.mem msgAt 32) (room : V.fee ≤ H.room s.mem)
    (checks : SigCache.Checks p lib H V) :
    Served p lib (fun t => t.pc = link ∧ t.regs 2 = sp ∧ t.regs 27 = c.thread ∧
      t.regs 10 &&& 0xff = BaseVerify.verdict key.bytes sig.bytes.dropLast msg ∧
      GoSpent H sp [] V.fee s.mem t.mem) s := by
  obtain ⟨given, again⟩ := record_at f record keyAt sigAt size stored source
  have deep := frame.deep.1
  dsimp only at deep
  have inner : GoFrame p H ⟨sp, depth, 0⟩ c.thread
      (Among I [(sp + word 416, 104), (msgAt, 32)]) s.mem s.mem := by
    refine (f.enter (d := depth) (top := 0) (Nat.le_refl _) (Nat.zero_le _)).sources
      fun r mem => ?_
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl
    · exact Source.slot f (Nat.le_refl _) (Nat.zero_le _) (show 416 + 104 ≤ 648 by decide)
    exact source.enter f (Nat.le_refl _) (Nat.zero_le _)
  have code (t) (mem : t ∈ BaseVerify.texts) :
      Linked p (Among I [(sp + word 416, 104), (msgAt, 32)]) s.mem t :=
    (env.text t (List.mem_append_right _ mem)).widen f
  have ecdsa : EcdsaCode p I V start :=
    ⟨env.text _ (List.mem_append_right _ (.tail _ (.tail _ (.tail _ (.head _))))),
      fun x mem => ⟨(env.images.2 x mem).1.1, (env.images.2 x mem).1.2, (env.images.2 x mem).2⟩,
      env.barrier.1.mono fun _ h => h.1, env.barrier.1.mono fun _ h => h.2, env.barrier.2⟩
  refine (checks _ s key.bytes sig.bytes.dropLast msg depth (code _ (.tail _ (.head _)))
    (code _ (.tail _ (.tail _ (.head _)))) (ecdsa.now (fun _ => .inl) f.same)
    (by rw [stack, thread]; exact inner) (by omega) pc (by rw [back]; exact even)
    (by rw [cache]; exact env.cache.now (fun _ => .inl) f.same) (by rw [arg]; exact given)
    (by rw [arg]; exact again) parsed ?_ size room).mono fun t reply =>
      ⟨reply.back.1.trans back, reply.back.2.1.trans stack, reply.back.2.2.trans thread, reply.bit,
        reply.grown, fun x safe _ => reply.kept x (by rw [stack]; exact safe)⟩
  have := keyAt.2.2.1
  have := sigAt.2.2.1
  rw [List.length_dropLast]
  omega

end BtcLean.Impl.ISA.RV64.Multisig
