import BtcLean.Impl.ISA.X86.WitnessHashScript
import BtcLean.Impl.ISA.SerializerAmount
import BtcLean.Script.Sighash.WitnessV0

/-!
  # The BIP143 preimage written by x86-64 SignatureHash

  The eleven writes start with a new hash context. The caller's
  transaction, script and amount lie outside the routine's stack
  block, so no call can change them before they are read. The three
  hashes are read from the routine's own locals.

  Checked claims:
  * The context holds exactly the independent BIP143 preimage when the
    last write returns.
  * The three hashes enter the message unchanged.
-/

namespace BtcLean.Impl.ISA.X86.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open CoreSha (Service library)
open Core.Sha (Buffered)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs : Word} {m : Memory} {os : List (Word × Nat)}
  {g : Nat → Word} {t : State} {bytes : List UInt8} {off back o v : Word}
  {post : State → Prop}

/-- A caller range that can be read and lies outside the stack block. -/
def Foreign (p : Permissions) (sp a : Word) (n : Nat) : Prop :=
  UserSpan p.readable a n ∧ Away sp a n

/-- Part of a caller range is a caller range. -/
theorem Foreign.field {a : Word} {n : Nat} (h : Foreign p sp a n) (o k : Nat)
    (fits : o + k ≤ n) : Foreign p sp (a + BitVec.ofNat 64 o) k :=
  ⟨h.1.field o k fits, DisjointRead.field h.2 o k fits⟩

/-- The start of a caller range. -/
theorem Foreign.head {a : Word} {n : Nat} (h : Foreign p sp a n) (k : Nat) (fits : k ≤ n) :
    Foreign p sp a k := by
  simpa using h.field 0 k (by omega)

/-- The caller's transaction, script and amount as the routine reads them.
The script has either storage form. -/
structure Operands (p : Permissions) (sp : Word) (m : Memory) (tx row script data amt : Word)
    (i : Nat) (body : TxBody) (input : TxIn) (code : List UInt8) (amount : UInt64) :
    Prop where
  /-- The transaction header is a caller range. -/
  header : Foreign p sp tx 56
  /-- The version is at offset 48. -/
  version : (readLE m (tx + 48#64) 4).truncate 32 = body.version.toBitVec
  /-- The lock time is at offset 52. -/
  lockTime : (readLE m (tx + 52#64) 4).truncate 32 = body.lockTime.toBitVec
  /-- The input vector starts at the first header word. -/
  rows : readLE m tx 8 + word (104 * i) = row
  /-- The signed input is in the transaction. -/
  signed : body.inputs.val[i]? = some input
  /-- The input record is a caller range. -/
  record : Foreign p sp row 76
  /-- The outpoint hash is at the start of the record. -/
  txid : ShaReply.argument m row 32#64 = input.prevout.txid.bytes
  /-- The output number follows it. -/
  vout : (readLE m (row + 32#64) 4).truncate 32 = input.prevout.vout.toBitVec
  /-- The sequence is at offset 72. -/
  sequence : (readLE m (row + 72#64) 4).truncate 32 = input.sequence.toBitVec
  /-- The script object is a caller range. -/
  object : Foreign p sp script 32
  /-- The object has the inline or the external form. -/
  form : readLE m (script + 28#64) 4 = word code.length ∧ code.length ≤ 28 ∧ script = data ∨
    readLE m (script + 28#64) 4 = word (code.length + 29) ∧ readLE m script 8 = data
  /-- The script length fits the object. -/
  small : code.length < 2 ^ 31
  /-- The script bytes are a caller range. -/
  payload : Foreign p sp data code.length
  /-- They are the script code. -/
  script : ShaReply.argument m data (word code.length) = code
  /-- The amount is a caller range. -/
  money : Foreign p sp amt 8
  /-- It holds the spent amount. -/
  amount : readLE m amt 8 = amount.toBitVec

/-- The caller's values survive every write in the block. -/
theorem Operands.after {tx row script data amt : Word} {i : Nat} {body : TxBody} {input : TxIn}
    {code : List UInt8} {amount : UInt64} {heap : Memory}
    (h : Operands p sp m tx row script data amt i body input code amount)
    (keep : Changes (spots sp os) m heap) (fit : Within os) :
    Operands p sp heap tx row script data amt i body input code amount := by
  have same {a : Word} {n : Nat} (away : Foreign p sp a n) : readLE heap a n = readLE m a n :=
    keep.read (away.2.clear fit)
  have copy {a len : Word} (away : Foreign p sp a len.toNat) :
      ShaReply.argument heap a len = ShaReply.argument m a len :=
    keep.argument (away.2.clear fit)
  have len : (word code.length).toNat = code.length := by
    have := h.small
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  have size := same (h.object.field 28 4 (by decide))
  have lead := same (h.object.head 8 (by decide))
  exact { h with
    version := same (h.header.field 48 4 (by decide)) ▸ h.version
    lockTime := same (h.header.field 52 4 (by decide)) ▸ h.lockTime
    rows := same (h.header.head 8 (by decide)) ▸ h.rows
    txid := (copy (h.record.head 32 (by decide))).trans h.txid
    vout := same (h.record.field 32 4 (by decide)) ▸ h.vout
    sequence := same (h.record.field 72 4 (by decide)) ▸ h.sequence
    form := by rw [size, lead]; exact h.form
    script := (copy (by rw [len]; exact h.payload)).trans h.script
    amount := (same h.money).trans h.amount }

/-- The ranges changed while the preimage is written: the stack below,
two groups of temporaries and the hash context. -/
def writing : List (Word × Nat) := [below, (112#64, 24), (160#64, 8), (ctxAt, 104)]

/-- A store inside one offset range changes only that range. -/
theorem spotStore {n : Nat} {r : Word × Nat} (mem : r ∈ os)
    (fits : (o - r.1).toNat + n ≤ r.2) (m : Memory) (v : Word) :
    Changes (spots sp os) m (storeLE n m (sp + o) v) := by
  refine Changes.store (List.mem_map.mpr ⟨r, mem, rfl⟩) fits ?_ m v
  rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_assoc, BitVec.add_comm r.1,
    BitVec.sub_add_cancel]

/-- The writer facts for the main context. -/
theorem Env.writer (env : Env p sp m) : Writer p (sp + ctxAt) (sp := sp) m (spots sp writing) := by
  refine ⟨env, ?_, by simp [writing, spots], by simp [writing, spots],
    env.load ctxAt 104 (by decide), env.store ctxAt 104 (by decide),
    DisjointRead.atOffsets sp (by decide)⟩
  intro r mem
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
  exact env.store q.1 q.2 ((by decide : Within writing) q inside)

/-- A stage while the main context receives input. -/
abbrev At (sp fs : Word) (m : Memory) := Stage sp fs m (spots sp writing) (sp + ctxAt)

private theorem temp_clear (sp : Word) :
    Clear (spots sp [(112#64, 24), (160#64, 8)]) (sp + ctxAt) 104 :=
  clearSpot sp ctxAt 104 (by decide)

private theorem temp_sub (sp : Word) :
    ∀ r ∈ spots sp [(112#64, 24), (160#64, 8)], r ∈ spots sp writing := by
  simp [spots, writing]

/-- A four-byte field appends its little-endian encoding from a local copy. -/
private theorem copy4 {g' : Nat → Word} (env : Env p sp m) (h : At sp fs m g bytes off t)
    (run : CheckedArrives p t (fun u => Call .write sp fs g' (storeLE 4 t.mem (sp + o) v)
      (sp + ctxAt) back u ∧ u.regs 6 = sp + o ∧ u.regs 2 = 4#64))
    {x : UInt32} (val : v.truncate 32 = x.toBitVec)
    (fits : bytes.length + 4 < 2 ^ 64)
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ u, At sp fs m g' (bytes ++ Codec.encode x) back u → Served p (library p) post u)
    (room : (o - 112#64).toNat + 4 ≤ 24 := by decide)
    (span : (o + 4104#64).toNat + 4 ≤ 4896 := by decide)
    (off1 : ∀ i : Fin 4, 104 ≤ (o + BitVec.ofNat 64 i.val - ctxAt).toNat := by decide)
    (off2 : ∀ i : Fin 4, 4104 ≤ (o + BitVec.ofNat 64 i.val - below.1).toNat := by decide) :
    Served p (library p) post t := by
  refine h.write env.writer run (spotStore (r := (112#64, 24)) (by simp) room _ _)
    (temp_sub sp) (temp_clear sp) (SerializerWord.read32 (v := x) ?_)
    (env.load o 4 span) (DisjointRead.atOffsets sp off1) (DisjointRead.atOffsets sp off2)
    fits user (fun u next' _ => next u next')
  rw [Btcd.RiscV.readLE_store32]
  simpa using val

/-- A 32-bit load keeps the low half of the word. -/
private theorem narrow (x : Word) : (resize false x).truncate 32 = x.truncate 32 := by
  simp [resize]

/-- A cached hash is appended from its local copy. -/
private theorem hash32 {g' : Nat → Word} (env : Env p sp m) (h : At sp fs m g bytes off t)
    (run : CheckedArrives p t (fun u => Call .write sp fs g' t.mem
      (sp + ctxAt) back u ∧ u.regs 6 = sp + o ∧ u.regs 2 = 32#64))
    {x : List UInt8} (val : ShaReply.argument m (sp + o) 32#64 = x)
    (fits : bytes.length + 32 < 2 ^ 64)
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ u, At sp fs m g' (bytes ++ x) back u → Served p (library p) post u)
    (span : (o + 4104#64).toNat + 32 ≤ 4896 := by decide)
    (gap : ∀ r ∈ writing, ∀ i : Fin 32, r.2 ≤ (o + BitVec.ofNat 64 i.val - r.1).toNat := by
      decide) :
    Served p (library p) post t := by
  have clear := clearSpot sp o 32 gap
  refine h.write env.writer run Changes.refl (temp_sub sp) (temp_clear sp)
    ((h.mem.argument clear).trans val) (env.load o 32 span)
    (clear (sp + ctxAt, 104) (by simp [spots, writing]))
    (clear (sp + below.1, below.2) (by simp [spots, writing]))
    ?_ user (fun u next' _ => next u next')
  rw [← val]
  simpa [ShaReply.argument] using fits

/-- A caller range is appended in place. -/
theorem direct {g' : Nat → Word} {src len : Word} (env : Env p sp m)
    (h : At sp fs m g bytes off t)
    (run : CheckedArrives p t (fun u => Call .write sp fs g' t.mem
      (sp + ctxAt) back u ∧ u.regs 6 = src ∧ u.regs 2 = len))
    {x : List UInt8} (source : Foreign p sp src len.toNat)
    (val : ShaReply.argument m src len = x)
    (fits : bytes.length + x.length < 2 ^ 64)
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ u, At sp fs m g' (bytes ++ x) back u → Served p (library p) post u) :
    Served p (library p) post t := by
  have clear := source.2.clear (os := writing) (by decide)
  exact h.write env.writer run Changes.refl (temp_sub sp) (temp_clear sp)
    ((h.mem.argument clear).trans val) source.1
    (clear (sp + ctxAt, 104) (by simp [spots, writing]))
    (clear (sp + below.1, below.2) (by simp [spots, writing]))
    fits user (fun u next' _ => next u next')

/-- The amount is appended from its eight-byte local copy. -/
private theorem copy8 {g' : Nat → Word} (env : Env p sp m) (h : At sp fs m g bytes off t)
    (run : CheckedArrives p t (fun u => Call .write sp fs g' (storeLE 8 t.mem (sp + 160#64) v)
      (sp + ctxAt) back u ∧ u.regs 6 = sp + 160#64 ∧ u.regs 2 = 8#64))
    {x : UInt64} (val : v = x.toBitVec)
    (fits : bytes.length + 8 < 2 ^ 64)
    (user : (here + back).toNat < 2 ^ 47)
    (next : ∀ u, At sp fs m g' (bytes ++ Codec.encode x) back u → Served p (library p) post u) :
    Served p (library p) post t := by
  refine h.write env.writer run (spotStore (r := (160#64, 8)) (by simp) (by decide) _ _)
    (temp_sub sp) (temp_clear sp) (SerializerWord.read64 (v := x) ?_)
    (env.load 160#64 8 (by decide)) (DisjointRead.atOffsets sp (by decide))
    (DisjointRead.atOffsets sp (by decide))
    fits user (fun u next' _ => next u next')
  rw [Scan.read_eight, val]

/-- The live registers when the first field is written. -/
structure Bank (g : Nat → Word) (sp tx script amt : Word) (i : Nat) : Prop where
  /-- RBX holds the script object. -/
  script : g 3 = script
  /-- RBP holds the hash context. -/
  ctx : g 5 = sp + ctxAt
  /-- R13 holds the amount pointer. -/
  amount : g 13 = amt
  /-- R14 holds the input index. -/
  index : g 14 = word i
  /-- R15 holds the transaction. -/
  tx : g 15 = tx

/-- From an empty context the eleven writes produce the BIP143 preimage.
The locals at 176, 208 and 240 supply its three hashes. -/
theorem message {tx row script data amt : Word} {i : Nat} {body : TxBody} {input : TxIn}
    {code : List UInt8} {amount : UInt64} {hashType : UInt32}
    (env : Env p sp m) (ops : Operands p sp m tx row script data amt i body input code amount)
    (kind : (readLE m (sp + 44#64) 4).truncate 32 = hashType.toBitVec)
    (prevouts : ShaReply.argument m (sp + 176#64) 32#64 =
      hashPrevouts (inputCommitments body) hashType)
    (sequences : ShaReply.argument m (sp + 208#64) 32#64 =
      hashSequence (inputCommitments body) hashType)
    (outputs : ShaReply.argument m (sp + 240#64) 32#64 =
      hashOutputs body.outputs.val i hashType)
    (bank : Bank g sp tx script amt i)
    (h : Stage sp fs m (spots sp writing) (sp + ctxAt) g [] 1527#64 t)
    (next : ∀ u, Stage sp fs m (spots sp writing) (sp + ctxAt)
      (located g (word (104 * i)) row) (witnessV0Preimage code amount body i hashType)
      1849#64 u → Served p (library p) post u) :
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
      (at_ : At sp fs m g' b k u) (away : Foreign p sp a n) :
      readLE u.mem a n = readLE m a n :=
    at_.mem.read (away.2.clear (by decide))
  have live {u : State} {b : List UInt8} {k : Word} {g' : Nat → Word}
      (at_ : At sp fs m g' b k u) : Env p sp u.mem := env.within at_.mem (by decide)
  have ver := ops.header.field 48 4 (by decide)
  have lock := ops.header.field 52 4 (by decide)
  have head := ops.header.head 8 (by decide)
  have out := ops.record.field 32 4 (by decide)
  have seq := ops.record.field 72 4 (by decide)
  have size := ops.object.field 28 4 (by decide)
  have lead := ops.object.head 8 (by decide)
  refine copy4 env h (versionSite h.toPoint (live h) bank.ctx bank.tx ver.1)
    (x := body.version) ?_ ?_ (by decide) fun t1 h1 => ?_
  · rw [narrow, keep h ver]
    exact ops.version
  · simp
  refine hash32 env h1 (prevoutsSite h1.toPoint (live h1) bank.ctx) prevouts ?_ (by decide)
    fun t2 h2 => ?_
  · simp [four]
  refine hash32 env h2 (sequencesSite h2.toPoint (live h2) bank.ctx) sequences ?_ (by decide)
    fun t3 h3 => ?_
  · simp [four, hp]
  refine direct env h3 (outpointSite h3.toPoint (live h3) bank.ctx bank.tx bank.index
    (by rw [keep h3 head]; exact ops.rows) head.1) (ops.record.head 32 (by decide)) ops.txid ?_
    (by decide) fun t4 h4 => ?_
  · simp [four, hp, hs, ht]
  have at12 : located g (word (104 * i)) row 12 = word (104 * i) := rfl
  have at14 : located g (word (104 * i)) row 14 = row := rfl
  refine copy4 env h4 (voutSite h4.toPoint (live h4) bank.ctx at14 out.1)
    (x := input.prevout.vout) ?_ ?_ (by decide) fun t5 h5 => ?_
  · rw [narrow, keep h4 out]
    exact ops.vout
  · simp [four, hp, hs, ht]
  refine h5.count env.writer (countSite h5.toPoint (live h5) bank.ctx bank.script
    (n := code.length) ?_ small size.1) Changes.refl (temp_sub sp) (temp_clear sp)
    (input := CompactSize.encode (UInt64.ofNat code.length)) ?_ ?_ (by decide) fun t6 h6 => ?_
  · rw [keep h5 size]
    exact ops.form.imp (fun f => ⟨f.1, f.2.1⟩) (fun f => f.1)
  · rfl
  · simp only [List.length_append, List.length_nil, four, hp, hs, ht]
    omega
  have rest : ∀ u, At sp fs m (located g (word (104 * i)) row)
      ([] ++ Codec.encode body.version ++ hashPrevouts (inputCommitments body) hashType ++
        hashSequence (inputCommitments body) hashType ++ input.prevout.txid.bytes ++
        Codec.encode input.prevout.vout ++ CompactSize.encode (UInt64.ofNat code.length) ++
        code) 1713#64 u → Served p (library p) post u := by
    intro t7 h7
    refine copy8 env h7 (amountSite h7.toPoint (live h7) bank.ctx bank.amount ops.money.1)
      (x := amount) ?_ ?_ (by decide) fun t8 h8 => ?_
    · rw [keep h7 ops.money]
      exact ops.amount
    · simp only [List.length_append, List.length_nil, four, hp, hs, ht]
      omega
    refine copy4 env h8 (nSequenceSite h8.toPoint (live h8) bank.ctx bank.tx at12
      (by rw [keep h8 head]; exact ops.rows) head.1 seq.1) (x := input.sequence) ?_ ?_
      (by decide) fun t9 h9 => ?_
    · rw [narrow, keep h8 seq]
      exact ops.sequence
    · simp only [List.length_append, List.length_nil, four, eight, hp, hs, ht]
      omega
    refine hash32 env h9 (outputsSite h9.toPoint (live h9) bank.ctx) outputs ?_ (by decide)
      fun t10 h10 => ?_
    · simp only [List.length_append, List.length_nil, four, eight, hp, hs, ht]
      omega
    refine copy4 env h10 (lockTimeSite h10.toPoint (live h10) bank.ctx bank.tx lock.1)
      (x := body.lockTime) ?_ ?_ (by decide) fun t11 h11 => ?_
    · rw [narrow, keep h10 lock]
      exact ops.lockTime
    · simp only [List.length_append, List.length_nil, four, eight, hp, hs, ht, ho]
      omega
    refine copy4 env h11 (hashTypeSite h11.toPoint (live h11) bank.ctx)
      (x := hashType) ?_ ?_ (by decide) fun t12 h12 => ?_
    · rw [narrow, h11.mem.read (clearSpot sp 44#64 4 (by decide))]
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
    obtain ⟨_, t7, path, h7, same⟩ := emptySite h6.toPoint (live h6) bank.script
      (form.imp (fun f => f.1) (fun f => f.1)) size.1
    refine .code path (rest t7 ⟨h7, ?_⟩)
    rw [same, List.append_nil]
    exact h6.data
  · have fit : (word code.length).toNat = code.length := by
      rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
    refine direct env h6 (scriptSite h6.toPoint (live h6) bank.ctx bank.script form small some
      ops.object.1) (by rw [fit]; exact ops.payload) ops.script ?_ (by decide) rest
    simp only [List.length_append, List.length_nil, four, hp, hs, ht]
    omega

end BtcLean.Impl.ISA.X86.Eval.WitnessHash
