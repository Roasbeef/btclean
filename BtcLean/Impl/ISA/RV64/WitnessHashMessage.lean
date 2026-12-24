import BtcLean.Impl.ISA.RV64.WitnessHashScript
import BtcLean.Impl.ISA.RV64.WitnessHashOperands
import BtcLean.Impl.ISA.RV64.WitnessHashBank
import BtcLean.Impl.ISA.SerializerAmount
import BtcLean.Script.Sighash.WitnessV0

/-!
  # The BIP143 preimage written by RV64 SignatureHash

  The eleven writes start with a new hash context. The caller's
  transaction, script and amount lie outside the routine's stack
  block, so no call can change them before they are read. The three
  hashes are read from the routine's own locals.

  Checked claims:
  * The context holds exactly the independent BIP143 preimage when the
    last write returns.
  * The three hashes enter the message unchanged.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open CoreSha (Service library)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

variable {p : Permissions} {sp : Word} {m : Memory} {os : List (Word × Nat)}
  {g : Nat → Word} {t : State} {bytes : List UInt8} {off back o v : Word}
  {post : State → Prop}

/-- The ranges changed while the preimage is written: the stack below,
two groups of temporaries and the hash context. -/
def writing : List (Word × Nat) := [below, (112#64, 24), (160#64, 8), (ctxAt, 104)]

/-- The writer facts for the main context. -/
theorem Env.writer (env : Env p sp m) : Writer p sp ctxAt m (spots sp writing) := by
  refine ⟨env, ?_, by simp [writing, spots], by simp [writing, spots],
    by decide, by decide, DisjointRead.atOffsets sp (by decide)⟩
  intro r mem
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
  exact env.store q.1 q.2 ((by decide : Within writing) q inside)

/-- A stage while the main context receives input. -/
abbrev At (sp : Word) (m : Memory) := Stage sp m (spots sp writing) ctxAt

private theorem temp_clear (sp : Word) :
    Clear (spots sp [(112#64, 24), (160#64, 8)]) (sp + ctxAt) 104 :=
  clearSpot sp ctxAt 104 (by decide)

private theorem temp_sub (sp : Word) :
    ∀ r ∈ spots sp [(112#64, 24), (160#64, 8)], r ∈ spots sp writing := by
  simp [spots, writing]

/-- A four-byte field appends its little-endian encoding from a local copy. -/
private theorem copy4 {g' : Nat → Word} (env : Env p sp m) (h : At sp m g bytes off t)
    (run : CheckedArrives p t (fun u => Call .write sp g' (storeLE 4 t.mem (sp + o) v)
      (sp + ctxAt) back u ∧ u.regs 11 = sp + o ∧ u.regs 12 = 4#64))
    {x : UInt32} (val : v.truncate 32 = x.toBitVec)
    (fits : bytes.length + 4 < 2 ^ 64)
    (even : (here + back).toNat % 2 = 0)
    (next : ∀ u, At sp m g' (bytes ++ Codec.encode x) back u → Served p (library p) post u)
    (room : (o - 112#64).toNat + 4 ≤ 24 := by decide)
    (span : (o - below.1).toNat + 4 ≤ 4928 := by decide)
    (off1 : ∀ i : Fin 4, 104 ≤ (o + BitVec.ofNat 64 i.val - ctxAt).toNat := by decide)
    (off2 : ∀ i : Fin 4, 4096 ≤ (o + BitVec.ofNat 64 i.val - below.1).toNat := by decide) :
    Served p (library p) post t := by
  refine h.write env.writer run (spotStore (r := (112#64, 24)) (by simp) room _ _)
    (temp_sub sp) (temp_clear sp) (SerializerWord.read32 (v := x) ?_)
    (env.load o 4 span) (DisjointRead.atOffsets sp off1) (DisjointRead.atOffsets sp off2)
    fits even (fun u next' _ => next u next')
  rw [Btcd.RiscV.readLE_store32]
  simpa using val

/-- A cached hash is appended from its local copy. -/
private theorem hash32 {g' : Nat → Word} (env : Env p sp m) (h : At sp m g bytes off t)
    (run : CheckedArrives p t (fun u => Call .write sp g' t.mem
      (sp + ctxAt) back u ∧ u.regs 11 = sp + o ∧ u.regs 12 = 32#64))
    {x : List UInt8} (val : ShaReply.argument m (sp + o) 32#64 = x)
    (fits : bytes.length + 32 < 2 ^ 64)
    (even : (here + back).toNat % 2 = 0)
    (next : ∀ u, At sp m g' (bytes ++ x) back u → Served p (library p) post u)
    (span : (o - below.1).toNat + 32 ≤ 4928 := by decide)
    (gap : ∀ r ∈ writing, ∀ i : Fin 32, r.2 ≤ (o + BitVec.ofNat 64 i.val - r.1).toNat := by
      decide) :
    Served p (library p) post t := by
  have clear := clearSpot sp o 32 gap
  refine h.write env.writer run Changes.refl (temp_sub sp) (temp_clear sp)
    ((h.mem.argument clear).trans val) (env.load o 32 span)
    (clear (sp + ctxAt, 104) (by simp [spots, writing]))
    (clear (sp + below.1, below.2) (by simp [spots, writing]))
    ?_ even (fun u next' _ => next u next')
  rw [← val]
  simpa [ShaReply.argument] using fits

/-- A caller range is appended in place. -/
theorem direct {g' : Nat → Word} {src len : Word} (env : Env p sp m)
    (h : At sp m g bytes off t)
    (run : CheckedArrives p t (fun u => Call .write sp g' t.mem
      (sp + ctxAt) back u ∧ u.regs 11 = src ∧ u.regs 12 = len))
    {x : List UInt8} (source : Foreign p sp src len.toNat)
    (val : ShaReply.argument m src len = x)
    (fits : bytes.length + x.length < 2 ^ 64)
    (even : (here + back).toNat % 2 = 0)
    (next : ∀ u, At sp m g' (bytes ++ x) back u → Served p (library p) post u) :
    Served p (library p) post t := by
  have clear := source.2.clear (os := writing) (by decide)
  exact h.write env.writer run Changes.refl (temp_sub sp) (temp_clear sp)
    ((h.mem.argument clear).trans val) source.1
    (clear (sp + ctxAt, 104) (by simp [spots, writing]))
    (clear (sp + below.1, below.2) (by simp [spots, writing]))
    fits even (fun u next' _ => next u next')

/-- The amount is appended from its eight-byte local copy. -/
private theorem copy8 {g' : Nat → Word} (env : Env p sp m) (h : At sp m g bytes off t)
    (run : CheckedArrives p t (fun u => Call .write sp g' (storeLE 8 t.mem (sp + 160#64) v)
      (sp + ctxAt) back u ∧ u.regs 11 = sp + 160#64 ∧ u.regs 12 = 8#64))
    {x : UInt64} (val : v = x.toBitVec)
    (fits : bytes.length + 8 < 2 ^ 64)
    (even : (here + back).toNat % 2 = 0)
    (next : ∀ u, At sp m g' (bytes ++ Codec.encode x) back u → Served p (library p) post u) :
    Served p (library p) post t := by
  refine h.write env.writer run (spotStore (r := (160#64, 8)) (by simp) (by decide) _ _)
    (temp_sub sp) (temp_clear sp) (SerializerWord.read64 (v := x) ?_)
    (env.load 160#64 8 (by decide)) (DisjointRead.atOffsets sp (by decide))
    (DisjointRead.atOffsets sp (by decide))
    fits even (fun u next' _ => next u next')
  rw [Scan.read_eight, val]

/-- From an empty context the eleven writes produce the BIP143 preimage.
The locals at 176, 208 and 240 supply its three hashes. -/
theorem message {tx row script data amt : Word} {i : Nat} {body : TxBody} {input : TxIn}
    {code : List UInt8} {amount : UInt64} {hashType : UInt32}
    (env : Env p sp m) (ops : Operands p sp m tx row script data amt i body input code amount)
    (kind : (readLE m (sp + 48#64) 8).truncate 32 = hashType.toBitVec)
    (prevouts : ShaReply.argument m (sp + 176#64) 32#64 =
      hashPrevouts (inputCommitments body) hashType)
    (sequences : ShaReply.argument m (sp + 208#64) 32#64 =
      hashSequence (inputCommitments body) hashType)
    (outputs : ShaReply.argument m (sp + 240#64) 32#64 =
      hashOutputs body.outputs.val i hashType)
    (even : Aligned tx row script amt) (bank : Bank g sp tx script amt i)
    (h : At sp m g [] 1436#64 t)
    (next : ∀ u, At sp m
      (located g (word (104 * i)) row) (witnessV0Preimage code amount body i hashType)
      1644#64 u → Served p (library p) post u) :
    Served p (library p) post t := by
  have hp : (hashPrevouts (inputCommitments body) hashType).length = 32 := by
    rw [← prevouts]; simp [ShaReply.argument]
  have hs : (hashSequence (inputCommitments body) hashType).length = 32 := by
    rw [← sequences]; simp [ShaReply.argument]
  have ho : (hashOutputs body.outputs.val i hashType).length = 32 := by
    rw [← outputs]; simp [ShaReply.argument]
  have ht : input.prevout.txid.bytes.length = 32 := input.prevout.txid.property
  have hc := CompactSize.encode_length_le (UInt64.ofNat code.length)
  have small := ops.small
  have four (x : UInt32) : (Codec.encode x).length = 4 := rfl
  have eight (x : UInt64) : (Codec.encode x).length = 8 := rfl
  have keep {a : Word} {n : Nat} {u : State} {b : List UInt8} {k : Word} {g' : Nat → Word}
      (at_ : At sp m g' b k u) (away : Foreign p sp a n) :
      readLE u.mem a n = readLE m a n :=
    at_.mem.read (away.2.clear (by decide))
  have live {u : State} {b : List UInt8} {k : Word} {g' : Nat → Word}
      (at_ : At sp m g' b k u) : Env p sp u.mem := env.within at_.mem (by decide)
  have ver := ops.header.field 48 4 (by decide)
  have lock := ops.header.field 52 4 (by decide)
  have head := ops.header.head 8 (by decide)
  have out := ops.record.field 32 4 (by decide)
  have seq := ops.record.field 72 4 (by decide)
  have size := ops.object.field 28 4 (by decide)
  have lead := ops.object.head 8 (by decide)
  refine copy4 env h (versionSite h.toPoint (live h) bank.ctx bank.tx
    (ver.word even.tx (by decide)))
    (x := body.version) ?_ ?_ (by decide) fun t1 h1 => ?_
  · rw [signed_low, keep h ver]
    exact ops.version
  · simp
  refine hash32 env h1 (prevoutsSite h1.toPoint (live h1) bank.ctx bank.prevouts) prevouts ?_
    (by decide) fun t2 h2 => ?_
  · simp [four]
  refine hash32 env h2 (sequencesSite h2.toPoint (live h2) bank.ctx bank.sequences) sequences ?_
    (by decide) fun t3 h3 => ?_
  · simp [four, hp]
  refine direct env h3 (outpointSite h3.toPoint (live h3) bank.ctx bank.tx bank.index
    (by rw [keep h3 head]; exact ops.rows) ⟨even.tx, head.1⟩)
    (ops.record.head 32 (by decide)) ops.txid ?_ (by decide) fun t4 h4 => ?_
  · simp [four, hp, hs, ht]
  have atDist : located g (word (104 * i)) row 9 = word (104 * i) := rfl
  have atRow : located g (word (104 * i)) row 20 = row := rfl
  refine copy4 env h4 (voutSite h4.toPoint (live h4) bank.ctx atRow (out.word even.row (by decide)))
    (x := input.prevout.vout) ?_ ?_ (by decide) fun t5 h5 => ?_
  · rw [signed_low, keep h4 out]
    exact ops.vout
  · simp [four, hp, hs, ht]
  refine h5.count env.writer (countSite h5.toPoint (live h5) bank.ctx bank.script
    (n := code.length) ?_ small (size.word even.script (by decide)))
    Changes.refl (temp_sub sp) (temp_clear sp)
    (input := CompactSize.encode (UInt64.ofNat code.length)) ?_ ?_ (by decide) fun t6 h6 => ?_
  · rw [keep h5 size]
    exact ops.form.imp (fun f => ⟨f.1, f.2.1⟩) (fun f => f.1)
  · rfl
  · simp only [List.length_append, List.length_nil, four, hp, hs, ht]
    omega
  have rest : ∀ u, At sp m (located g (word (104 * i)) row)
      ([] ++ Codec.encode body.version ++ hashPrevouts (inputCommitments body) hashType ++
        hashSequence (inputCommitments body) hashType ++ input.prevout.txid.bytes ++
        Codec.encode input.prevout.vout ++ CompactSize.encode (UInt64.ofNat code.length) ++
        code) 1566#64 u → Served p (library p) post u := by
    intro t7 h7
    refine copy8 env h7 (amountSite h7.toPoint (live h7) bank.ctx bank.amount
      ⟨even.amt, ops.money.1⟩) (x := amount) ?_ ?_ (by decide) fun t8 h8 => ?_
    · rw [keep h7 ops.money]
      exact ops.amount
    · simp only [List.length_append, List.length_nil, four, hp, hs, ht]
      omega
    refine copy4 env h8 (nSequenceSite h8.toPoint (live h8) bank.ctx bank.tx atDist
      (by rw [keep h8 head]; exact ops.rows)
      ⟨even.tx, head.1⟩ (seq.word even.row (by decide))) (x := input.sequence) ?_ ?_
      (by decide) fun t9 h9 => ?_
    · rw [signed_low, keep h8 seq]
      exact ops.sequence
    · simp only [List.length_append, List.length_nil, four, eight, hp, hs, ht]
      omega
    refine hash32 env h9 (outputsSite h9.toPoint (live h9) bank.ctx bank.outputs) outputs ?_
      (by decide) fun t10 h10 => ?_
    · simp only [List.length_append, List.length_nil, four, eight, hp, hs, ht]
      omega
    refine copy4 env h10 (lockTimeSite h10.toPoint (live h10) bank.ctx bank.tx
      (lock.word even.tx (by decide)))
      (x := body.lockTime) ?_ ?_ (by decide) fun t11 h11 => ?_
    · rw [signed_low, keep h10 lock]
      exact ops.lockTime
    · simp only [List.length_append, List.length_nil, four, eight, hp, hs, ht, ho]
      omega
    refine copy4 env h11 (hashTypeSite h11.toPoint (live h11) bank.ctx)
      (x := hashType) ?_ ?_ (by decide) fun t12 h12 => ?_
    · rw [h11.mem.read (clearSpot sp 48#64 8 (by decide))]
      exact kind
    · simp only [List.length_append, List.length_nil, four, eight, hp, hs, ht, ho]
      omega
    refine next t12 ?_
    have point : Codec.encode input.prevout =
        input.prevout.txid.bytes ++ Codec.encode input.prevout.vout := rfl
    rw [witnessV0Preimage_eq _ _ _ _ ops.signed, point, serializeScriptCode]
    simpa only [List.nil_append, List.append_assoc] using h12
  have form : readLE t6.mem (script + 28#64) 4 = word code.length ∧ code.length ≤ 28 ∧
      script = data ∨ readLE t6.mem (script + 28#64) 4 = word (code.length + 29) ∧
      readLE t6.mem script 8 = data := by
    rw [keep h6 size, keep h6 lead]
    exact ops.form
  rcases Nat.eq_zero_or_pos code.length with none | some
  · obtain rfl := List.length_eq_zero_iff.mp none
    obtain ⟨t7, path, h7, same⟩ := emptySite h6.toPoint (live h6) bank.script
      (form.imp (fun f => f.1) (fun f => f.1)) (size.word even.script (by decide))
    refine .code path (rest t7 ⟨h7, ?_⟩)
    rw [same, List.append_nil]
    exact h6.data
  · have fit : (word code.length).toNat = code.length := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine direct env h6 (scriptSite h6.toPoint (live h6) bank.ctx bank.script form small some
      (size.word even.script (by decide)) ⟨even.script, lead.1⟩)
      (by rw [fit]; exact ops.payload) ops.script ?_ (by decide) rest
    simp only [List.length_append, List.length_nil, four, hp, hs, ht]
    omega

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
