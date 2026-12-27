import BtcLean.Impl.ISA.CachedHashes
import BtcLean.Impl.ISA.RV64.OpCheckSigVerify
import BtcLean.Impl.ISA.RV64.WitnessServices

/-!
  # The RV64 CHECKSIG opcode calls the segwit verifier

  In a script of a version-zero witness program the constructor writes a
  segwit verifier. The opcode then calls Verify on it in the same way as on
  the base verifier.

  Checked claims:
  * The object that the constructor wrote is a segwit verifier object.
  * Every run from the call reaches the test of the result with the verdict of
    the Script rule for one witness signature check.
-/

namespace BtcLean.Impl.ISA.RV64.OpCheckSig

open BtcLean.Script (SpendContext)
open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64.Digest (Service)
open BtcLean.Impl.ISA.RV64.Execute
open BtcLean.Impl.ISA.RV64.SigParse (Object)
open BtcLean.Impl.ISA.RV64.WitnessVerify (WitnessObject segwitCost wrapper wrapperRun linkedMore
  segwitTexts)
open BtcLean.Impl.ISA.Spend.TxRead (count)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {S V E : Service} {a : StackArea}
  {c : Call} {flags : Script.Flags} {script sig key : List UInt8} {method : UInt8}
  {m heap : Memory} {spent e fee : Nat} {s : State} {ctx : SpendContext}

/-- The bytes that the segwit verifier may read. -/
abbrev seen (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory) (x : Word) : Prop :=
  a.Input p H m x ∨ Near (a.sp + word 432) 288 x

/-- Go widens the hash type to 32 bits. -/
private theorem method_wide (method : UInt8) :
    method.toBitVec.zeroExtend 64 = method.toUInt32.toBitVec.zeroExtend 64 := by
  apply BitVec.eq_of_toNat_eq
  have small := method.toBitVec.isLt
  rw [UInt8.toBitVec_toUInt32]
  simp only [BitVec.zeroExtend, BitVec.toNat_setWidth]
  omega

/-- The object of the constructor is a segwit verifier object. -/
theorem witnessObject (object : Object true c.vm c.slices c.cur key.length sig.length
      script.length method (a.sp + word 432) heap) (step : a.Step H spent m heap)
    (env : Env p H S V E a c flags script sig key m)
    (frame : Frame p H S V E a c script sig key) (present : readLE m (c.vm + 96) 8 ≠ 0) :
    WitnessObject (fun x => p.readable x ∧ seen p H a m x) heap (a.sp + word 432 + 8) c.vm
      (c.signs script.length method m) key sig.dropLast := by
  obtain ⟨_, r, fields, words, last⟩ := object
  have held := frame.place.held
  have lined := frame.place.aligned
  have top := frame.top
  have caps := frame.caps
  have whole := (held.base held.write).1
  have at_ (i : Nat) (hi : i < 13) := words i hi
  have first := at_ 0 (by decide)
  rw [show a.sp + word 432 + 8 + word (8 * 0) = a.sp + word 432 + 8 from BitVec.add_zero _]
    at first
  have input {b : Word} {n : Nat} (h : Span (a.Input p H m) b n) :
      Span (fun x => p.readable x ∧ seen p H a m x) b n := h.mono fun _ h => ⟨h.read, .inl h⟩
  have kept (off : Nat) (fits : off + 8 ≤ 440) :
      readLE heap (c.vm + word off) 8 = readLE m (c.vm + word off) 8 :=
    step.read (env.engine.field off 8 fits)
  have small {n : Nat} (lt : n < 2 ^ 63) : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have split (x : Word) (i j : Nat) : x + word i + word j = x + word (i + j) := by
    rw [word, word, word, BitVec.ofNat_add, BitVec.add_assoc]
  have slice {off cap : Nat} {ptr : Word} {bytes : List UInt8}
      (ptrAt : readLE heap (a.sp + word 432 + 8 + word off) 8 = ptr)
      (sizeAt : readLE heap (a.sp + word 432 + 8 + word (off + 8)) 8 = word bytes.length)
      (capAt : readLE heap (a.sp + word 432 + 8 + word (off + 16)) 8 = word cap)
      (fits : bytes.length ≤ cap ∧ cap < 2 ^ 63) (held : SigParse.Bytes p H a m ptr bytes) :
      SliceAt (fun x => p.readable x ∧ seen p H a m x) heap (a.sp + word 432 + 8 + word off)
        bytes := by
    rw [← split] at sizeAt capAt
    exact {
      size := sizeAt
      room := by
        rw [show readLE heap (a.sp + word 432 + 8 + word off + 16) 8 = word cap from capAt,
          small fits.2]
        exact fits
      span := by rw [ptrAt]; exact input held.1
      bytes := by
        rw [ptrAt]
        exact ShaReply.reads rfl (by omega) (held.after step).2 }
  rw [fields.method] at last
  have kind := method_word (four_small _ _) last
  have derSize : sig.dropLast.length = sig.length - 1 := List.length_dropLast
  exact {
    aligned := by
      refine ⟨?_, lined.2.2⟩
      rw [BitVec.toNat_add, BitVec.toNat_add, word, BitVec.toNat_ofNat]
      simp only [BitVec.reduceToNat]
      omega
    span := by
      have span := held.high (off := 440) (n := 112) held.read (by omega)
      have near := (Near.span (held.high (off := 432) (n := 288) held.read (by omega))).field
        8 112 (by decide)
      refine ⟨near.1, fun i hi => ⟨?_, .inr (near.2 i hi)⟩⟩
      have eq := span.2 i hi
      rwa [show a.sp + word 440 = a.sp + word 432 + 8 from (split _ 432 8).symm] at eq
    engineSpan := input env.engine
    engine := first.trans fields.engine
    der := slice (off := 32) ((at_ 4 (by decide)).trans fields.derAt.1)
      ((at_ 5 (by decide)).trans (fields.derAt.2.1.trans (by rw [derSize])))
      ((at_ 6 (by decide)).trans fields.derAt.2.2) ⟨by omega, caps.1.2⟩ env.sigAt.dropLast
    key := slice (off := 56) ((at_ 7 (by decide)).trans fields.keyAt.1)
      ((at_ 8 (by decide)).trans fields.keyAt.2.1) ((at_ 9 (by decide)).trans fields.keyAt.2.2)
      caps.2 env.keyAt
    script := ⟨(at_ 10 (by decide)).trans fields.codeAt.1,
      (at_ 11 (by decide)).trans fields.codeAt.2.1, (at_ 12 (by decide)).trans fields.codeAt.2.2⟩
    type := kind.trans (method_wide method)
    caps := by
      refine ⟨?_, ?_⟩
      · refine (congrArg BitVec.toNat ((at_ 6 (by decide)).trans fields.derAt.2.2)).trans_lt ?_
        rw [small caps.1.2]
        exact caps.1.2
      refine (congrArg BitVec.toNat ((at_ 9 (by decide)).trans fields.keyAt.2.2)).trans_lt ?_
      rw [small caps.2.2]
      exact caps.2.2
    tx := rfl
    index := (kept 72 (by decide)).trans env.index
    hashes := ⟨kept 96 (by decide), present⟩
    amount := kept 416 (by decide) }

/-- The verdict of the segwit verifier is the ECDSA check of the Script rule. -/
theorem witnessVerdict {raw : List UInt8} {v : Segwit.Args} {depth i : Nat} {I : Word → Prop}
    (env : Segwit.Env p lib H depth I m e fee v raw i) (last : sig.getLast? = some method)
    (type : v.hashType = method.toUInt32) (tx : Spend.TxRead.body m v.tx = ctx.tx.body)
    (index : i = ctx.index) (amount : UInt64.ofBitVec v.amount = ctx.amount)
    (other : ¬WitnessScriptCode.KeyHash raw) :
    Secp256k1.Ecdsa.verifyEncoded false key sig.dropLast (SegwitHash.digest m v raw i) =
      ctx.checkEcdsa sig key raw .witnessV0 := by
  rw [SegwitHash.digest_eq env, show WitnessScriptCode.expand raw = raw from ite_eq_right other, tx,
    index, amount, type]
  unfold SpendContext.checkEcdsa
  rw [last]
  rfl

/-- From the call of Verify to the test of its result. -/
theorem Paused.verifyWitness (paused : Paused p H S V E a c flags script sig key spent m s.mem)
    (start : Env p H S V E a c flags script sig key m)
    (frame : Frame p H S V E a c script sig key)
    (serves : WitnessServices p lib H V (a.Input p H m) e fee m) (enough : e + 776 ≤ a.depth)
    (hashes : CachedHashes (a.Input p H m) m (readLE m (c.vm + 96) 8) ctx.tx.body)
    (cached : writerAssert.Cached p H s.mem)
    (pc : s.pc = btcdRV64OpcodeCheckSigBase + 2032)
    (stack : s.regs 2 = a.sp) (thread : s.regs 27 = c.thread) (nil : s.regs 13 = 0)
    (object : Object true c.vm c.slices c.cur key.length sig.length script.length method
      (a.sp + word 432) s.mem) (present : readLE m (c.vm + 96) 8 ≠ 0)
    (last : sig.getLast? = some method) (strict : sig.length ≤ 520)
    (tx : Spend.TxRead.body m (c.vm + 8) = ctx.tx.body) (index : c.index = ctx.index)
    (amount : UInt64.ofBitVec (readLE m (c.vm + 416) 8) = ctx.amount)
    (valid : c.index < count m (c.vm + 8 + 8))
    (other : ¬WitnessScriptCode.KeyHash (script.drop c.cur.sep))
    (room : segwitCost H V fee ≤ H.room s.mem) (parsed : key.length ≠ 32) :
    Served p lib (Verdict p H S V E a c flags script sig key
      (ctx.checkEcdsa sig key (script.drop c.cur.sep) .witnessV0)
      (spent + segwitCost H V fee) m) s := by
  have held := frame.place.held
  have lined := frame.place.aligned
  have top := frame.top
  have deep := frame.deep
  have ne : sig ≠ [] := by rintro rfl; cases last
  have opcode : (btcdRV64OpcodeCheckSigBase, btcdRV64OpcodeCheckSig) ∈ texts := .head _
  have call := callSigVerifier (r := s.regs) (paused.env.code _ opcode).2 (frame.code _ opcode)
    stack nil
  rw [← pc] at call
  refine Served.block call fun t ⟨tpc, tlink, tsp, tg, arg, tmem⟩ => ?_
  have first : GoFrame p H a c.thread (a.Input p H m) m m := {
    held := held
    aligned := lined.1
    used := start.used
    guard := ⟨lined.2.1, start.guard.mono fun _ h => h.read, start.guard⟩
    bound := start.bound
    mark := start.mark
    off := fun _ h => h.away
    same := fun _ _ => rfl
    safe := fun _ h => h.safe }
  have area := SavedStack.GoFrame.stepped first paused.step
  have nest := area.nest (k := 0) (d := a.depth) (top := 0) 432 288 (by omega) (by omega)
    (by omega) rfl
  rw [show a.sp - word 0 = a.sp from BitVec.sub_zero _] at nest
  have env := serves.env enough start frame hashes.span valid method
  have texts' (x) (mem : x ∈ witnessTexts) : Linked p (seen p H a m) s.mem x :=
    linkedMore (serves.texts x mem) (fun _ h => .inl h) area.same
  have own := witnessObject object paused.step start frame present
  have tag : (p.readable (a.sp + word 432) ∧ seen p H a m (a.sp + word 432)) ∧
      s.mem (a.sp + word 432) = 2 := by
    refine ⟨⟨?_, .inr ?_⟩, ?_⟩
    · exact (held.base held.read).2 432 (by omega)
    · unfold Near
      rw [BitVec.sub_self]
      decide
    have low := congrArg (BitVec.truncate 8) object.tag
    simpa [readLE, makerTag] using low
  refine (wrapperRun (D := a.depth) (I := seen p H a m) (s := t) (vm := c.vm) (e := e) (fee := fee)
    (V := V) (v := c.signs script.length method m) (raw := script.drop c.cur.sep) (i := c.index)
    (key := key) (der := sig.dropLast)
    (by rw [tmem]; exact env.widen area)
    (by rw [tmem]; exact env.hashed area (hashes.hashed tx))
    (by rw [tmem]; exact texts' _ (.head _))
    (fun x mem => by
      rw [tmem]
      exact texts' x (by
        unfold witnessTexts
        exact List.mem_append_left _ (List.mem_append_left _ (List.mem_append_right _ mem))))
    serves.checks (by rw [tmem]; exact serves.given.now (fun _ h => .inl h) area.same)
    (by
      rw [tmem, show readLE s.mem (c.vm + 88) 8 = _ from
        paused.step.read (start.engine.field 88 8 (by decide))]
      exact start.cache.now (fun _ h => .inl h) area.same)
    (by rw [tmem, tsp, tg, thread]; exact nest) (by rw [tmem]; exact cached)
    (by omega) tpc (by rw [tlink]; decide)
    (by rw [arg, tmem]; exact tag) (by rw [arg, tmem]; exact own) parsed
    ⟨frame.limit.2, by
      have := List.length_pos_of_ne_nil ne
      rw [List.length_dropLast]
      omega⟩ (by rw [tmem]; exact room)).bind fun w done => ?_
  have kept : ∀ x, H.Safe a.sp s.mem x → w.mem x = s.mem x := fun x safe => by
    rw [done.kept x (by rw [tsp, tmem]; exact safe), tmem]
  have step : a.Step H (segwitCost H V fee) s.mem w.mem :=
    ⟨by have := done.grown; rwa [tmem] at this, fun x safe _ => kept x safe⟩
  have quiet : Quiet a.sp s.mem w.mem := fun off mem i hi => by
    simp only [offsets, List.mem_cons, List.not_mem_nil, or_false] at mem
    exact kept _ (paused.env.used.area.2 _ (by omega))
  have after := paused.after frame step quiet
  have wpc := done.back.1.trans tlink
  have wsp := done.back.2.1.trans tsp
  have whole : Span p.readable a.sp 1104 := by
    simpa [word] using held.high (off := 0) (n := 1104) held.read (by omega)
  have reload := proofReload (r := w.regs) (m := w.mem) (after.env.code _ opcode).2
    (frame.code _ opcode)
    (by rw [wsp]; exact Spend.rvSlot whole lined.1 (by decide) (by decide) (by decide))
    (by rw [wsp]; exact Spend.rvSlot whole lined.1 (by decide) (by decide) (by decide))
  rw [← wpc] at reload
  refine Served.block reload fun x ⟨xpc, xsp, xg, xbit, xlen, xvm, xmem⟩ => .done ?_
  rw [wsp] at xlen xvm
  refine ⟨.inl ⟨xpc, ?_, xlen.trans after.slots.size, xvm.trans after.slots.engine⟩,
    xsp.trans wsp, xg.trans (done.back.2.2.trans (tg.trans thread)), xmem ▸ after⟩
  rw [xbit, done.bit]
  have same : SegwitHash.digest t.mem (c.signs script.length method m) (script.drop c.cur.sep)
      c.index = SegwitHash.digest m (c.signs script.length method m) (script.drop c.cur.sep)
      c.index := by
    unfold SegwitHash.digest
    rw [tmem, env.body area]
  rw [same, witnessVerdict env last rfl tx index amount other]

end BtcLean.Impl.ISA.RV64.OpCheckSig
