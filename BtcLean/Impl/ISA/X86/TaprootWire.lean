import BtcLean.Impl.ISA.X86.TaprootStage

/-!
  # The wire writers in the btcd BIP341 signature hash on x86-64

  For the hash types with ANYONECANPAY the function writes the outpoint of the
  signed input and the output that it spends. Both records are inputs.

  Checked claims:
  * Each call extends the message by the serialization of its record.
-/

namespace BtcLean.Impl.ISA.X86.Taproot

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Spend
open BtcLean.Impl.ISA.Taproot
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash (ScriptPathExtension)
open BtcLean.Serialize

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g o a b q src : Word}
  {depth e fee cost size n i most : Nat} {I : Word → Prop} {start : Memory}
  {l : Fields} {c : State → Prop} {msg : List UInt8} {s : State} {post : State → Prop} {v : Args}
  {kind : UInt8} {outs : List TxOut} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension}

namespace Stage

/-- An input range is a slice for the callees, and it misses the buffer. -/
theorem input (h : Stage p H sp g depth I start o c l cost size msg s)
    (span : Span (fun x => p.readable x ∧ I x) src n) :
    Source p H ⟨sp, depth, 272⟩ s.mem src n ∧
      ∀ ptr cap, GoBuffer p H ⟨sp, depth, 272⟩ I start o ptr cap msg s.mem →
        Clear (GoBuffer.objects o ptr cap) src n := by
  refine ⟨.input h.seat.locals.frame (span.mono fun _ h => h.1) (span.mono fun _ h => h.2),
    fun ptr cap buffer r mem i hi => ?_⟩
  exact (buffer.fresh r mem).1.apart _ (span.2 i hi).2

/-- The registers of a wire writer. -/
def Wire (s : State) (o src : Word) : Prop :=
  s.regs 0 = btcdAMD64WriterITabBase ∧ s.regs 3 = o ∧ s.regs 1 = 0 ∧ s.regs 7 = 0 ∧
    s.regs 6 = src

/-- The function appends the outpoint in an input record. -/
theorem outpoint (h : Stage p H sp g depth I start o (Calls btcdAMD64WriteOutPointBase b sp g) l
    cost size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (args : Wire s o src)
    (align : src.toNat % 8 = 0) (span : Span (fun x => p.readable x ∧ I x) src 36)
    (avoid : Avoid l [(0, 32)] 272) (small : size + 36 ≤ most) (left : cost + fee ≤ H.room start)
    (next : ∀ t, t.regs 0 = 0 → Stage p H sp g depth I start o (Runs b sp g) l (cost + fee)
      (size + 36)
      (msg ++ ShaReply.argument start src 36) t → Served p lib post t) :
    Served p lib post s := by
  obtain ⟨s10, s11, s12, s13, s14⟩ := args
  have frame := h.seat.locals.frame
  obtain ⟨source, apart⟩ := h.input span
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  have deep := env.deep
  have enter := h.run.enter (slots := 40) frame
    (env.texts (_, btcdAMD64WriteOutPoint) (by simp [texts])) deep (by decide)
  refine (env.writers.outpoint I start start ptr cap msg _ s (fun _ => id) (fun _ _ => rfl) enter
    s10
    ((env.constants (btcdAMD64WriterITabBase, btcdAMD64WriterITab) (by simp [constants])).now frame)
    h.seat.locals.effect.grown ?_ s12 s13 ?_ (h.room left) (by rw [s14]; exact align) ?_ ?_).bind
    fun t ⟨ret, err, reply, effect⟩ => next t err ?_
  · rw [s11]
    exact h.run.buffer frame deep (by decide) buffer
  · have := h.short
    omega
  · rw [s14]
    exact h.run.source frame deep (by decide) source
  · rw [s11, s14]
    exact apart ptr cap buffer
  rw [s11, s14, frame.argument (len := 36) (span.mono fun _ h => h.2)] at reply
  rw [s11] at effect
  refine h.back (by omega) buffer ret reply effect avoid (by decide) (by decide) (Nat.le_of_eq ?_)
  exact List.length_ofFn

/-- The function appends an output record. -/
theorem output (h : Stage p H sp g depth I start o (Calls btcdAMD64WriteTxOutBase b sp g) l cost
    size msg s)
    (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (args : Wire s o src)
    (align : src.toNat % 8 = 0) (span : Span (fun x => p.readable x ∧ I x) src 32)
    (lock : Span (fun x => p.readable x ∧ I x) (readLE start (src + 8) 8)
      (TxRead.count start (src + 8)))
    (full : TxRead.count start (src + 8) ≤ (readLE start (src + 24) 8).toNat)
    (avoid : Avoid l [(0, 32)] 272)
    (small : size + (Codec.encode (TxRead.output start src)).length ≤ most)
    (left : cost + fee ≤ H.room start)
    (next : ∀ t, t.regs 0 = 0 → Stage p H sp g depth I start o (Runs b sp g) l (cost + fee)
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
  obtain ⟨source, apart⟩ := h.input span
  obtain ⟨source', apart'⟩ := h.input lock
  obtain ⟨ptr, cap, buffer⟩ := h.seat.buffer
  have deep := env.deep
  have enter := h.run.enter (slots := 40) frame
    (env.texts (_, btcdAMD64WriteTxOut) (by simp [texts])) deep (by decide)
  refine (env.writers.output I start start ptr cap msg _ s (fun _ => id) (fun _ _ => rfl) enter s10
    ((env.constants (btcdAMD64WriterITabBase, btcdAMD64WriterITab) (by simp [constants])).now frame)
    h.seat.locals.effect.grown ?_ s12 s13 ?_ (h.room left) (by rw [s14]; exact align) ?_ ?_ ?_ ?_
    ?_).bind
    fun t ⟨ret, err, reply, effect⟩ => next t err ?_
  · rw [s11]
    exact h.run.buffer frame deep (by decide) buffer
  · have := h.short
    rw [s14, record]
    omega
  · rw [s14]
    exact h.run.source frame deep (by decide) source
  · rw [s11, s14]
    exact apart ptr cap buffer
  · rw [s14, ptrAt, lenAt]
    exact h.run.source frame deep (by decide) source'
  · rw [s11, s14, ptrAt, lenAt]
    exact apart' ptr cap buffer
  · rw [s14, lenAt, show readLE s.mem (src + 24) 8 = _ from
      frame.read ((span.field 24 8 (by decide)).mono fun _ h => h.2)]
    exact full
  rw [s11, s14, record] at reply
  rw [s11] at effect
  exact h.back (by omega) buffer ret reply effect avoid (by decide) (by decide) (Nat.le_refl _)

/-- The function appends a cached or computed hash of 32 input bytes. -/
theorem hash (h : Stage p H sp g depth I start o (Calls btcdAMD64BufferWriteBase b sp g) l cost
      size msg s) (env : Env p lib H depth I start e fee v kind i outs q annex ext most)
    (args : s.regs 0 = o ∧ s.regs 3 = src ∧ s.regs 1 = 32 ∧ 32 ≤ (s.regs 7).toNat)
    (span : Span (fun x => p.readable x ∧ I x) src 32) {hash : List UInt8}
    (bytes : ShaReply.argument start src 32 = hash)
    (avoid : Avoid l [(0, 32)] 272) (small : size + 32 ≤ most) (left : cost + fee ≤ H.room start)
    (next : ∀ t, Stage p H sp g depth I start o (Runs b sp g) l (cost + fee) (size + 32)
      (msg ++ hash) t →
      Served p lib post t) : Served p lib post s := by
  have len : hash.length = 32 := by
    rw [← bytes]
    exact List.length_ofFn
  obtain ⟨source, apart⟩ := h.input span
  rw [← len] at source apart small args
  refine h.write env args.1 args.2.1 ?_ args.2.2.2 source apart ?_ avoid small left
    fun t _ ht => next t (by rwa [len] at ht)
  · rw [args.2.2.1, len]
    rfl
  rw [len]
  exact (h.seat.locals.frame.argument (len := 32) (span.mono fun _ h => h.2)).trans bytes

end Stage

end BtcLean.Impl.ISA.X86.Taproot
