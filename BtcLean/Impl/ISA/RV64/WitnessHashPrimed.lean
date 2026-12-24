import BtcLean.Impl.ISA.RV64.WitnessHashRoute

/-!
  # The three RV64 BIP143 hashes for every hash type

  The two tests for ANYONECANPAY split the selection. Without that flag
  the outpoint hash is copied first, and the sequence hash follows
  unless the base type is NONE or SINGLE. Core spills its cache pointer
  before each of these two copies.

  Checked claims:
  * Every hash type reaches the main constructor with all three hashes
    in their slots.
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


variable {p : Permissions} {sp cache tx w script amt : Word} {m : Memory}
  {g b : Nat → Word} {x : UInt32} {i : Nat} {body : TxBody} {t : State} {post : State → Prop}

/-- The spill of the cache pointer is a store to the first word. -/
private theorem spill (mem : Memory) (sp v : Word) :
    Changes (spots sp [(0#64, 8)]) mem (storeLE 8 mem sp v) := by
  have := spotStore (sp := sp) (o := 0#64) (n := 8) (r := (0#64, 8)) (os := [(0#64, 8)])
    (by simp) (by decide) mem v
  rwa [BitVec.add_zero] at this

/-- The hash type stays in its slot during the selection. -/
private theorem Route.typed (r : Route p sp m cache tx w x i body) {heap : Memory}
    (keep : Changes (spots sp selecting) m heap) : readLE heap (sp + 48#64) 8 = w :=
  (keep.read (clearSpot sp 48#64 8 (by decide))).trans r.slot

/-- The caller's records for the output that SINGLE signs. -/
def Signed (p : Permissions) (sp : Word) (m : Memory) (tx : Word) (i : Nat) (body : TxBody)
    (x : UInt32) : Prop :=
  isSingle x = true → ∀ out, body.outputs.val[i]? = some out →
    ∃ row data, readLE m (tx + 24#64) 8 + word (40 * i) = row ∧ row.toNat % 8 = 0 ∧
      OutputRow p sp m row data out

/-- With ANYONECANPAY the first two slots stay zero. -/
theorem Route.anyone (r : Route p sp m cache tx w x i body) (any : anyoneCanPay x = true)
    (h : Seat sp b script amt tx i m g zeroHash zeroHash zeroHash 1306#64 t)
    (part : g 18 = w &&& 30) (a4 : t.regs 14 = 1) (a7 : t.regs 17 = cache)
    (one : Signed p sp m tx i body x) (next : Ready p sp b script amt tx i m body x post) :
    Served p (library p) post t := by
  have hp : hashPrevouts (inputCommitments body) x = zeroHash := by simp [hashPrevouts, any]
  have hs : hashSequence (inputCommitments body) x = zeroHash := by simp [hashSequence, any]
  have h0 : Seat sp b script amt tx i m g (hashPrevouts (inputCommitments body) x)
      (hashSequence (inputCommitments body) x) zeroHash 1306#64 t := by
    rw [hp, hs]
    exact h
  have env := r.env.after h.mem r.env.selects
  refine Served.block (anyoneTest h.toPoint env r.kind part a4) fun u hu => ?_
  obtain ⟨pt, a7', mem⟩ := hu
  cases some : isSingle x || isNone x with
  | false =>
    rw [some, ite_eq_right (by decide)] at pt
    exact r.last some (a7'.trans a7) (h0.move pt mem ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl next
  | true =>
    rw [some, ite_eq_left rfl] at pt
    have h1 := h0.move pt mem ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    refine Served.block (baseReload pt (r.env.after h1.mem r.env.selects) r.kind
      (r.typed h1.mem)) fun v hv => ?_
    obtain ⟨pt, mem⟩ := hv
    have h2 := h1.move pt mem ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    cases isOne : isSingle x with
    | true =>
      rw [isOne, ite_eq_left rfl] at h2
      exact r.single isOne h2 rfl (one isOne) next
    | false =>
      rw [isOne, ite_eq_right (by decide)] at h2
      have none : isNone x = true := by simpa [isOne] using some
      have ho : hashOutputs body.outputs.val i x = zeroHash := by simp [hashOutputs, isOne, none]
      rw [← ho] at h2
      exact r.join h2 rfl next

/-- Without ANYONECANPAY the outpoint hash is copied. The base type
decides about the other two. -/
theorem Route.whole (r : Route p sp m cache tx w x i body) (any : anyoneCanPay x = false)
    (h : Seat sp b script amt tx i m g zeroHash zeroHash zeroHash 988#64 t)
    (part : g 18 = w &&& 30) (a4 : t.regs 14 = 1) (a7 : t.regs 17 = cache)
    (one : Signed p sp m tx i body x) (next : Ready p sp b script amt tx i m body x post) :
    Served p (library p) post t := by
  have env := r.env.after h.mem r.env.selects
  refine r.fetch h (prevoutsCopy h.toPoint env (r.typed h.mem) a4 a7) (q := 161) (spill _ _ _)
    (by simp [selecting]) (by decide) (by decide) (by decide)
    (by decide) fun t1 pt same delta => ?_
  rw [r.cached.prevouts] at same
  have hp : hashPrevouts (inputCommitments body) x =
      Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.fst)) := by
    simp [hashPrevouts, any]
  have s0 := h.slots.after (spill t.mem sp cache) (by decide)
  have h1 : Seat sp b script amt tx i m (basing g sp w) (hashPrevouts (inputCommitments body) x)
      zeroHash zeroHash 1024#64 t1 :=
    ⟨pt, h.script, h.index, h.amount, h.tx, h.fixed, same.trans hp.symm,
      (delta.argument (clearSpot sp _ _ (by decide))).trans s0.sequences,
      (delta.argument (clearSpot sp _ _ (by decide))).trans s0.outputs⟩
  have e1 := r.env.after h1.mem r.env.selects
  have held (mem heap : Memory) (o : Word) (keep : Changes (spots sp [below, (o, 32)])
      (storeLE 8 mem sp cache) heap)
      (gap : ∀ q ∈ [below, (o, 32)], ∀ j : Fin 8,
        q.2 ≤ (0#64 + BitVec.ofNat 64 j.val - q.1).toNat) :
      readLE heap sp 8 = cache := by
    have := keep.read (clearSpot sp 0#64 8 gap)
    rw [BitVec.add_zero] at this
    exact this.trans (Scan.read_eight ..)
  cases isOne : isSingle x with
  | true =>
    have hs : hashSequence (inputCommitments body) x = zeroHash := by simp [hashSequence, isOne]
    refine Served.block (baseSingle h1.toPoint e1 r.kind rfl part isOne) fun t2 hu => ?_
    have h2 := h1.move hu.1 hu.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact r.single isOne ⟨h2.toPoint, h2.script, h2.index, h2.amount, h2.tx, h2.fixed,
      h2.slots.prevouts,
      h2.slots.sequences.trans hs.symm, h2.slots.outputs⟩ rfl (one isOne) next
  | false =>
  cases none : isNone x with
  | true =>
    have hs : hashSequence (inputCommitments body) x = zeroHash := by simp [hashSequence, none]
    have ho : hashOutputs body.outputs.val i x = zeroHash := by simp [hashOutputs, isOne, none]
    refine Served.block (baseNone h1.toPoint e1 r.kind rfl part rfl isOne none) fun t2 hu => ?_
    have h2 := h1.move hu.1 hu.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
    exact r.joinLast ⟨h2.toPoint, h2.script, h2.index, h2.amount, h2.tx, h2.fixed,
      h2.slots.prevouts,
      h2.slots.sequences.trans hs.symm, h2.slots.outputs.trans ho.symm⟩ rfl rfl next
  | false =>
    have hs : hashSequence (inputCommitments body) x =
        Sha256.sha256d (encodeElems ((inputCommitments body).map Prod.snd)) := by
      simp [hashSequence, any, isOne, none]
    refine r.fetch h1 (sequencesCopy h1.toPoint e1 r.kind rfl
      (held _ _ _ delta (by decide)) isOne none) (q := 193) (spill _ _ _)
      (by simp [selecting]) (by decide) (by decide) (by decide) (by decide)
      fun t2 pt same delta => ?_
    rw [r.cached.sequences] at same
    have s1 := h1.slots.after (spill t1.mem sp cache) (by decide)
    have h2 : Seat sp b script amt tx i m (put (put (basing g sp w) 24 2) 23 (sp + 208#64))
        (hashPrevouts (inputCommitments body) x) (hashSequence (inputCommitments body) x)
        zeroHash 1062#64 t2 :=
      ⟨pt, h.script, h.index, h.amount, h.tx, h.fixed,
        (delta.argument (clearSpot sp _ _ (by decide))).trans s1.prevouts, same.trans hs.symm,
        (delta.argument (clearSpot sp _ _ (by decide))).trans s1.outputs⟩
    have all : (isSingle x || isNone x) = false := by rw [isOne, none]; rfl
    refine Served.block (outputsNext h2.toPoint (r.env.after h2.mem r.env.selects) r.kind part rfl
      (held _ _ _ delta (by decide)) all) fun t3 hu => ?_
    exact r.last all hu.2.1 (h2.move hu.1 hu.2.2 ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩) rfl rfl next

/-- From the cleared slots every hash type reaches the main constructor
with the three BIP143 hashes. -/
theorem Route.primed (r : Route p sp m cache tx w x i body)
    (h : Seat sp b script amt tx i m g zeroHash zeroHash zeroHash 980#64 t)
    (part : g 18 = w &&& 30) (a5 : t.regs 15 = w &&& 128) (a7 : t.regs 17 = cache)
    (one : Signed p sp m tx i body x) (next : Ready p sp b script amt tx i m body x post) :
    Served p (library p) post t := by
  have env := r.env.after h.mem r.env.selects
  have cached := r.cached.after h.mem (by decide)
  refine Served.block (readyTest h.toPoint env r.kind a5 a7 cached.ready
    (r.cached.part 257 1 (by decide) (by decide)).1) fun u hu => ?_
  obtain ⟨pt, a4, a7, mem⟩ := hu
  have h1 := h.move pt mem ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  cases any : anyoneCanPay x with
  | true =>
    rw [any, ite_eq_left rfl] at h1
    exact r.anyone any h1 part a4 a7 one next
  | false =>
    rw [any, ite_eq_right (by decide)] at h1
    exact r.whole any h1 part a4 a7 one next

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
