import BtcLean.Impl.ISA.RV64.TaprootStage

/-!
  # The wire writers in the btcd BIP341 signature hash on RV64

  For the hash types with ANYONECANPAY the function writes the outpoint of the
  signed input and the output that it spends. Both records are inputs.

  Checked claims:
  * Each call extends the message by the serialization of its record.
-/

namespace BtcLean.Impl.ISA.RV64.Taproot

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o a b q src : Word}
  {depth e fee cost size n i most : Nat} {I : Word → Prop} {start : Memory}
  {l : Fields} {msg : List UInt8} {s : State} {post : State → Prop} {v : Args}
  {kind : UInt8} {outs : List TxOut} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension}

namespace Stage

/-- An input range is a slice for the callees, and it misses the buffer. -/
theorem input (h : Stage p H sp g depth I start o a l cost size msg s)
    (span : Span (fun x => p.readable x ∧ I x) src n) :
    Source p H ⟨sp, depth, 280⟩ s.mem src n ∧
      ∀ ptr cap, GoBuffer p H ⟨sp, depth, 280⟩ I start o ptr cap msg s.mem →
        Clear (GoBuffer.objects o ptr cap) src n := by
  refine ⟨.input h.seat.locals.frame (span.mono fun _ h => h.1) (span.mono fun _ h => h.2),
    fun ptr cap buffer r mem i hi => ?_⟩
  exact (buffer.fresh r mem).1.apart _ (span.2 i hi).2

/-- The registers of a wire writer. -/
def Wire (s : State) (o src : Word) : Prop :=
  s.regs 10 = btcdRV64WriterITabBase ∧ s.regs 11 = o ∧ s.regs 12 = 0 ∧ s.regs 13 = 0 ∧
    s.regs 14 = src

/-- The function appends the outpoint in an input record. -/
theorem outpoint (h : Stage p H sp g depth I start o btcdRV64WriteOutPointBase l cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (args : Wire s o src)
    (align : src.toNat % 8 = 0) (span : Span (fun x => p.readable x ∧ I x) src 36)
    (avoid : Avoid l [(8, 32)] 280) (small : size + 36 ≤ most) (left : cost + fee ≤ H.room start)
    (next : ∀ t, t.regs 10 = 0 → Stage p H sp g depth I start o b l (cost + fee) (size + 36)
      (msg ++ ShaReply.argument start src 36) t → Served p lib post t) :
    Served p lib post s := by
  obtain ⟨s10, s11, s12, s13, s14⟩ := args
  have frame := h.seat.locals.frame
  obtain ⟨source, apart⟩ := h.input span
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  have enter := h.enter (high := 40) (code := btcdRV64WriteOutPoint)
    (env.texts _ (by simp [texts])) env.deep (by decide) link even
  refine (env.writers.outpoint I start ptr cap msg s (fun _ => id) (fun _ _ => rfl) enter s10
    ((env.constants (btcdRV64WriterITabBase, btcdRV64WriterITab) (by simp [constants])).now frame)
    ?_ s12 s13 ?_ (h.room left) (by rw [s14]; exact align) ?_ ?_).bind
    fun t ⟨ret, err, reply, effect⟩ => next t err ?_
  · rw [s11, h.stack]
    exact (buffer.enter frame env.deep (by decide : 40 ≤ 280)).held
  · have := h.short
    omega
  · rw [h.stack, s14]
    exact source.enter frame env.deep (by decide : 40 ≤ 280)
  · rw [s11, s14]
    exact apart ptr cap buffer
  rw [s11, s14, frame.argument (len := 36) (span.mono fun _ h => h.2)] at reply
  rw [s11] at effect
  refine h.back buffer ret link reply effect avoid (by decide) (by decide) (Nat.le_of_eq ?_)
  exact List.length_ofFn

/-- The function appends an output record. -/
theorem output (h : Stage p H sp g depth I start o btcdRV64WriteTxOutBase l cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (link : s.regs 1 = b) (even : b &&& ~~~1 = b) (args : Wire s o src)
    (align : src.toNat % 8 = 0) (span : Span (fun x => p.readable x ∧ I x) src 32)
    (lock : Span (fun x => p.readable x ∧ I x) (readLE start (src + 8) 8)
      (TxRead.count start (src + 8)))
    (full : TxRead.count start (src + 8) ≤ (readLE start (src + 24) 8).toNat ∧
      (readLE start (src + 24) 8).toNat < 2 ^ 63)
    (avoid : Avoid l [(8, 32)] 280)
    (small : size + (Codec.encode (TxRead.output start src)).length ≤ most)
    (left : cost + fee ≤ H.room start)
    (next : ∀ t, t.regs 10 = 0 → Stage p H sp g depth I start o b l (cost + fee)
      (size + (Codec.encode (TxRead.output start src)).length)
      (msg ++ Codec.encode (TxRead.output start src)) t → Served p lib post t) :
    Served p lib post s := by
  obtain ⟨s10, s11, s12, s13, s14⟩ := args
  have frame := h.seat.locals.frame
  have same : ∀ x, (p.readable x ∧ I x) → s.mem x = start x := fun x mem => frame.same x mem.2
  have record : TxRead.output s.mem src = TxRead.output start src :=
    TxRead.output_kept same span lock
  have ptrAt : readLE s.mem (src + 8) 8 = readLE start (src + 8) 8 :=
    frame.read ((span.field 8 8 (by decide)).mono fun _ h => h.2)
  have lenAt : TxRead.count s.mem (src + 8) = TxRead.count start (src + 8) := by
    rw [TxRead.count, TxRead.count, BitVec.add_assoc]
    exact congrArg BitVec.toNat (frame.read ((span.field 16 8 (by decide)).mono fun _ h => h.2))
  have capAt : readLE s.mem (src + 24) 8 = readLE start (src + 24) 8 :=
    frame.read ((span.field 24 8 (by decide)).mono fun _ h => h.2)
  obtain ⟨source, apart⟩ := h.input span
  obtain ⟨source', apart'⟩ := h.input lock
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  have enter := h.enter (high := 40) (code := btcdRV64WriteTxOut)
    (env.texts _ (by simp [texts])) env.deep (by decide) link even
  refine (env.writers.output I start ptr cap msg s (fun _ => id) (fun _ _ => rfl) enter s10
    ((env.constants (btcdRV64WriterITabBase, btcdRV64WriterITab) (by simp [constants])).now frame)
    ?_ s12 s13 ?_ (h.room left) (by rw [s14]; exact align) ?_ ?_ ?_ ?_ ?_).bind
    fun t ⟨ret, err, reply, effect⟩ => next t err ?_
  · rw [s11, h.stack]
    exact (buffer.enter frame env.deep (by decide : 40 ≤ 280)).held
  · have := h.short
    rw [s14, record]
    omega
  · rw [h.stack, s14]
    exact source.enter frame env.deep (by decide : 40 ≤ 280)
  · rw [s11, s14]
    exact apart ptr cap buffer
  · rw [h.stack, s14, ptrAt, lenAt]
    exact source'.enter frame env.deep (by decide : 40 ≤ 280)
  · rw [s11, s14, ptrAt, lenAt]
    exact apart' ptr cap buffer
  · rw [s14, lenAt, capAt]
    exact full
  rw [s11, s14, record] at reply
  rw [s11] at effect
  exact h.back buffer ret link reply effect avoid (by decide) (by decide) (Nat.le_refl _)

/-- The function appends a cached or computed hash of 32 input bytes. -/
theorem hash (h : Stage p H sp g depth I start o btcdRV64BufferWriteTrampolineBase l cost size
      msg s) (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (link : s.regs 1 = b) (even : b &&& ~~~1 = b)
    (args : s.regs 10 = o ∧ s.regs 11 = src ∧ s.regs 12 = 32 ∧ 32 ≤ (s.regs 13).toNat)
    (span : Span (fun x => p.readable x ∧ I x) src 32) {hash : List UInt8}
    (bytes : ShaReply.argument start src 32 = hash)
    (avoid : Avoid l [(8, 32)] 280) (small : size + 32 ≤ most) (left : cost + fee ≤ H.room start)
    (next : ∀ t, Stage p H sp g depth I start o b l (cost + fee) (size + 32) (msg ++ hash) t →
      Served p lib post t) : Served p lib post s := by
  have len : hash.length = 32 := by
    rw [← bytes]
    exact List.length_ofFn
  obtain ⟨source, apart⟩ := h.input span
  rw [← len] at source apart small args
  refine h.write env link even args.1 args.2.1 ?_ args.2.2.2 source apart ?_ avoid small left
    fun t _ ht => next t (by rwa [len] at ht)
  · rw [args.2.2.1, len]
    rfl
  rw [len]
  exact (h.seat.locals.frame.argument (len := 32) (span.mono fun _ h => h.2)).trans bytes

end Stage

end BtcLean.Impl.ISA.RV64.Taproot
