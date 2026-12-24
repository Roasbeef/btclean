import BtcLean.Impl.ISA.RV64.WitnessHashSeat

/-!
  # The three hashes before the RV64 BIP143 preimage

  The blocks and memcpy calls between the cleared slots and the main
  constructor join on every hash type. The caller's cache supplies the
  three hashes over the whole transaction. That the cache holds them is
  a hypothesis here. Core computes them before the first signature
  check.

  Checked claims:
  * Each of the three slots holds the hash that BIP143 commits to for
    the hash type.
  * SINGLE without a matching output leaves the last slot zero.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Sighash
open BtcLean.Serialize
open ShaReply (argument)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cache tx w script amt : Word} {m tmp : Memory}
  {g g' b : Nat → Word} {x : UInt32} {i : Nat} {body : TxBody} {off back : Word} {t u : State}
  {h₁ h₂ h₃ : List UInt8} {post : State → Prop}

/-- The facts that hold from the cleared slots to the constructor. -/
structure Route (p : Permissions) (sp : Word) (m : Memory) (cache tx w : Word) (x : UInt32)
    (i : Nat) (body : TxBody) : Prop where
  /-- The mapped code and stack block. -/
  env : Env p sp m
  /-- The hash type argument is in its local slot. -/
  slot : readLE m (sp + 48#64) 8 = w
  /-- Its low half is the hash type. -/
  kind : w.truncate 32 = x.toBitVec
  /-- The cache holds the hashes over the transaction. -/
  cached : Cached p sp m cache body
  /-- The transaction header is a caller range. -/
  header : Foreign p sp tx 56
  /-- It is aligned. -/
  even : tx.toNat % 8 = 0
  /-- The output vector has one 40-byte record for each output. -/
  gap : (readLE m (tx + 32#64) 8).toNat =
    (readLE m (tx + 24#64) 8).toNat + 40 * body.outputs.val.length
  /-- The output count is in the supported range. -/
  count : body.outputs.val.length ≤ 2 ^ 17
  /-- The index is a 32-bit value. -/
  small : i < 2 ^ 32
  /-- The linked multiplier for the output count is a caller range. -/
  cell : Foreign p sp coreRV64InverseFiveBase 8
  /-- It is the inverse of five. -/
  inverse : readLE m coreRV64InverseFiveBase 8 = 14757395258967641293

/-- The selection ranges are writable. -/
theorem Env.selects (env : Env p sp m) :
    ∀ r ∈ spots sp selecting, Span p.writable r.1 r.2 := by
  intro r mem
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
  exact env.store q.1 q.2 ((by decide : Within selecting) q inside)

/-- The continuation at the main constructor: every slot holds its hash
and its address is in S4, S7 or S6. -/
def Ready (p : Permissions) (sp : Word) (b : Nat → Word) (script amt tx : Word) (i : Nat)
    (m : Memory) (body : TxBody) (x : UInt32) (post : State → Prop) : Prop :=
  ∀ g u, Seat sp b script amt tx i m g (hashPrevouts (inputCommitments body) x)
    (hashSequence (inputCommitments body) x) (hashOutputs body.outputs.val i x) 1376#64 u →
    g 20 = sp + 176#64 → g 23 = sp + 208#64 → g 22 = sp + 240#64 → Served p (library p) post u

/-- The jump target that loads the last two slot addresses. -/
theorem Route.join (r : Route p sp m cache tx w x i body)
    (h : Seat sp b script amt tx i m g (hashPrevouts (inputCommitments body) x)
      (hashSequence (inputCommitments body) x) (hashOutputs body.outputs.val i x) 1368#64 t)
    (first : g 20 = sp + 176#64) (next : Ready p sp b script amt tx i m body x post) :
    Served p (library p) post t := by
  have env := r.env.after h.mem r.env.selects
  refine Served.block (slotsJoin h.toPoint env) fun u hu => ?_
  exact next _ u (h.move hu.1 hu.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) first rfl rfl

/-- The jump target that loads the third slot address. -/
theorem Route.joinLast (r : Route p sp m cache tx w x i body)
    (h : Seat sp b script amt tx i m g (hashPrevouts (inputCommitments body) x)
      (hashSequence (inputCommitments body) x) (hashOutputs body.outputs.val i x) 1372#64 t)
    (first : g 20 = sp + 176#64) (second : g 23 = sp + 208#64)
    (next : Ready p sp b script amt tx i m body x post) :
    Served p (library p) post t := by
  have env := r.env.after h.mem r.env.selects
  refine Served.block (slotJoin h.toPoint env) fun u hu => ?_
  exact next _ u (h.move hu.1 hu.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) first second rfl

/-- One memcpy from the cache to a slot. The spill of the cache pointer
is the only store that may precede it. -/
theorem Route.fetch (r : Route p sp m cache tx w x i body) {o : Word} {q : Nat}
    (h : Seat sp b script amt tx i m g h₁ h₂ h₃ off t)
    (run : CheckedArrives p t (fun u => Call .copy sp g' tmp (sp + o) back u ∧
      u.regs 11 = cache + BitVec.ofNat 64 q ∧ u.regs 12 = 32#64))
    (temps : Changes (spots sp [(0#64, 8)]) t.mem tmp)
    (out : (o, 32) ∈ selecting) (low : 161 ≤ q) (fits : q + 32 ≤ 258)
    (apart : ∀ j : Fin 32, 4096 ≤ (o + BitVec.ofNat 64 j.val - below.1).toNat)
    (even : (here + back).toNat % 2 = 0)
    (next : ∀ v, Point sp m (spots sp selecting) g' back v →
      argument v.mem (sp + o) 32#64 = argument m (cache + BitVec.ofNat 64 q) 32#64 →
      Changes (spots sp [below, (o, 32)]) tmp v.mem → Served p (library p) post v) :
    Served p (library p) post t := by
  have part := r.cached.part q 32 low fits
  have sound : Within selecting := by decide
  have temps' : Changes (spots sp selecting) t.mem tmp := spots_mono temps (by simp [selecting])
  have clear := part.2.clear sound
  refine h.toPoint.copy r.env r.env.selects (by simp [spots, selecting]) run temps'
    (List.mem_map.mpr ⟨_, out, rfl⟩) part.1 (clear (sp + o, 32) (List.mem_map.mpr ⟨_, out, rfl⟩))
    (clear (sp + below.1, below.2) (by simp [spots, selecting])) (DisjointRead.atOffsets sp apart)
    even fun v point same delta => next v point (same.trans ?_) delta
  exact (h.mem.trans temps').argument clear

/-- The copy of the output hash for a base type that covers all outputs. -/
theorem Route.last (r : Route p sp m cache tx w x i body)
    (full : (isSingle x || isNone x) = false) (a7 : t.regs 17 = cache)
    (h : Seat sp b script amt tx i m g (hashPrevouts (inputCommitments body) x)
      (hashSequence (inputCommitments body) x) zeroHash 1324#64 t)
    (first : g 20 = sp + 176#64) (second : g 23 = sp + 208#64)
    (next : Ready p sp b script amt tx i m body x post) :
    Served p (library p) post t := by
  have env := r.env.after h.mem r.env.selects
  refine r.fetch h (outputsCopy h.toPoint env a7) (q := 225) Changes.refl (by simp [selecting])
    (by decide) (by decide) (by decide) (by decide) fun v point same delta => ?_
  rw [r.cached.outputs] at same
  have all : hashOutputs body.outputs.val i x =
      Sha256.sha256d (encodeElems body.outputs.val) := by
    obtain ⟨one, two⟩ := Bool.or_eq_false_iff.mp full
    rw [hashOutputs, one, two]
    rfl
  have seat : Seat sp b script amt tx i m (put g 22 (sp + 240#64)) (hashPrevouts
      (inputCommitments body) x) (hashSequence (inputCommitments body) x)
      (hashOutputs body.outputs.val i x) 1346#64 v :=
    ⟨point, h.script, h.index, h.amount, h.tx, h.fixed,
      (delta.argument (clearSpot sp _ _ (by decide))).trans h.slots.prevouts,
      (delta.argument (clearSpot sp _ _ (by decide))).trans h.slots.sequences, same.trans all.symm⟩
  have env' := r.env.after seat.mem r.env.selects
  refine Served.block (outputsJoin seat.toPoint env') fun u hu => ?_
  exact next _ u (seat.move hu.1 hu.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) first second rfl

/-- SINGLE hashes the output at the signed index or leaves the slot zero. -/
theorem Route.single (r : Route p sp m cache tx w x i body) (isOne : isSingle x = true)
    (h : Seat sp b script amt tx i m g (hashPrevouts (inputCommitments body) x)
      (hashSequence (inputCommitments body) x) zeroHash 1872#64 t)
    (first : g 20 = sp + 176#64)
    (one : ∀ out, body.outputs.val[i]? = some out →
      ∃ row data, readLE m (tx + 24#64) 8 + word (40 * i) = row ∧ row.toNat % 8 = 0 ∧
        OutputRow p sp m row data out)
    (next : Ready p sp b script amt tx i m body x post) :
    Served p (library p) post t := by
  have within : Within selecting := by decide
  have env := r.env.after h.mem r.env.selects
  have link := r.header.field 24 8 (by decide)
  have stop := r.header.field 32 8 (by decide)
  refine Served.block (singleTest h.toPoint env h.tx h.index r.small
    (link.word r.even (by decide)) (stop.word r.even (by decide))
    (by rw [stop.keep h.mem within, link.keep h.mem within]; exact r.gap) r.count
    ⟨by decide, r.cell.1⟩ ((r.cell.keep h.mem within).trans r.inverse)) fun u hu => ?_
  by_cases lt : i < body.outputs.val.length
  · rw [ite_eq_left lt] at hu
    have h1 := h.move hu.1 hu.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨row, data, rows, aligned, rec⟩ := one _ (List.getElem?_eq_getElem lt)
    refine WitnessHash.single (r.env.after h1.mem r.env.selects) (h1.toPoint.rebase _)
      h1.index h1.tx r.even (by rw [link.keep h1.mem within]; exact rows) aligned link
      (rec.after h1.mem within) fun v pt out => ?_
    refine r.joinLast ⟨⟨pt.pc, pt.top, pt.kept, h1.mem.trans (spots_mono pt.mem ?_)⟩, h1.script,
      h1.index, h1.amount, h1.tx, h1.fixed, ?_, ?_, ?_⟩ first rfl next
    · simp [pairing, selecting]
    · exact (pt.mem.argument (clearSpot sp _ _ (by decide))).trans h1.slots.prevouts
    · exact (pt.mem.argument (clearSpot sp _ _ (by decide))).trans h1.slots.sequences
    · rw [out, hashOutputs, isOne, ite_eq_left rfl, List.getElem?_eq_getElem lt]
  · rw [ite_eq_right lt] at hu
    have none : hashOutputs body.outputs.val i x = zeroHash := by
      rw [hashOutputs, isOne, ite_eq_left rfl, List.getElem?_eq_none (Nat.not_lt.mp lt)]
    have h1 := h.move hu.1 hu.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    rw [← none] at h1
    exact r.join h1 first next

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
