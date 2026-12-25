import BtcLean.Impl.ISA.RV64.SchnorrHashHeader

/-!
  # The header fields of the RV64 Taproot signature hash

  This joins the hash type tests and the writes of the first fields, for
  both copies of the code.

  Checked claims:
  * The context receives the hash type, the version and the lock time.
  * The first local slot holds the output type.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Hasher
open StackBlock (spots spots_mono spotStore clearSpot)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp tx row : Word} {m : Memory} {g : Nat → Word} {t : State}
  {post : State → Prop} {kind : UInt8} {i k : Nat} {body : TxBody} {input : TxIn}
  {bytes : List UInt8}

/-- The low half of a sign-extended load is the loaded word. -/
theorem signed_field {heap : Memory} {a : Word} {x : UInt32}
    (h : (readLE heap a 4).truncate 32 = x.toBitVec) :
    (Eval.WitnessHash.signed (readLE heap a 4)).truncate 32 = x.toBitVec := by
  rw [Eval.WitnessHash.signed_low, h]

/-- The four header fields after the epoch byte. A hash type that BIP341
does not define leads to the return of false. -/
theorem headed (env : Env routine p sp m)
    (ops : Operands p.readable routine.zone sp m tx row i body input)
    (h : At sp m g bytes k 252#64 t) (ctx : g 24 = sp + ctxAt) (tx_ : g 8 = tx)
    (type : g 21 = wide kind) (room : k + 100 < 2 ^ 64)
    (bad : isValidHashType kind = false → ∀ u, Point routine sp m (spots sp working) g 132#64 u →
      Served p (library p) post u)
    (next : isValidHashType kind = true → ∀ u heap, Changes (spots sp working) m heap →
      readLE heap (sp + 0#64) 8 = scope kind →
      At sp heap (put g 21 (signs kind))
        (bytes ++ [kind] ++ Codec.encode body.version ++ Codec.encode body.lockTime) (k + 9)
        (if anyoneCanPay kind then 338#64 else 572#64) u → Served p (library p) post u) :
    Served p (library p) post t := by
  have version := ops.header.field 48 4 (by decide)
  have lock := ops.header.field 52 4 (by decide)
  by_cases zero : kind = 0
  · subst zero
    refine Served.block (defaultSite h.toPoint (h.live env) type) fun u hu => ?_
    have h0 : At sp m g bytes k 522#64 u := ⟨⟨hu.1, hu.2 ▸ h.data⟩, h.size⟩
    refine h0.copied env (zeroTypeSite h0.toPoint (h0.live env) ctx) (byte_copy _ _ _)
      (fun t1 h1 => ?_) (by omega)
    refine h1.copied env (zeroVersionSite h1.toPoint (h1.live env) ctx tx_
      (version.load ops.even (by decide))) (word_copy _ _ (x := body.version) (signed_field ?_))
      (fun t2 h2 => ?_) (by omega)
    · rw [version.keep h1.mem (by decide)]
      exact ops.version
    refine Served.block (zeroLockSite h2.toPoint (h2.live env) ctx tx_
      (lock.load ops.even (by decide))) fun t3 h3 => ?_
    obtain ⟨pc, top, kept, mem, a0, a1, a2⟩ := h3
    have step (o v : Word) (n : Nat) (heap : Memory) (q : Word × Nat) (mem : q ∈ working)
        (fit : (o - q.1).toNat + n ≤ q.2) :=
      spotStore (sp := sp) (o := o) (n := n) (os := working) mem fit heap v
    have first := (step 32#64 (Eval.WitnessHash.signed (readLE t2.mem (tx + 52#64) 4)) 4 t2.mem
      (28#64, 28) (by simp [working, writing]) (by decide)).trans
      (step 0#64 1 8 _ (0#64, 16) (by simp [working]) (by decide))
    rw [← mem] at first
    have change : Changes (spots sp working) m t3.mem :=
      (spots_mono h2.mem fun r mem => List.mem_cons_of_mem _ mem).trans first
    have kept32 : ShaReply.argument t3.mem (sp + 32#64) (BitVec.ofNat 64 4) =
        Codec.encode body.lockTime := by
      rw [mem]
      refine (Changes.argument (spotStore (sp := sp) (o := 0#64) (n := 8) (r := (0#64, 16))
        (os := [(0#64, 16)]) (by simp) (by decide) _ _) (clearSpot sp _ _ (by decide))).trans
        (word_copy _ _ (signed_field ?_))
      rw [lock.keep h2.mem (by decide)]
      exact ops.lockTime
    have data : Core.Sha.Buffered t3.mem (sp + ctxAt)
        (bytes ++ [0] ++ Codec.encode body.version) := by
      have one := h2.data.changes (spotStore (sp := sp) (o := 32#64) (n := 4) (r := (28#64, 28))
        (os := [(28#64, 28)]) (by simp) (by decide) _
        (Eval.WitnessHash.signed (readLE t2.mem (tx + 52#64) 4)))
        (clearSpot sp ctxAt 104 (by decide))
      have two := one.changes (spotStore (sp := sp) (o := 0#64) (n := 8) (r := (0#64, 16))
        (os := [(0#64, 16)]) (by simp) (by decide) _ 1) (clearSpot sp ctxAt 104 (by decide))
      rwa [← mem] at two
    have env0 := env.within change (by decide)
    have h3 : At sp t3.mem g (bytes ++ [0] ++ Codec.encode body.version) (k + 1 + 4) 566#64 t3 :=
      ⟨⟨⟨pc, top, kept, Changes.refl⟩, data⟩, h2.size⟩
    refine h3.write (main env0) (zeroLockCall h3.toPoint env0 a0 a1 a2) Changes.refl (ts := [])
      (by simp) (by simp [Clear]) kept32 (env0.load 32#64 4 (by decide))
      (DisjointRead.atOffsets sp (by decide)) (DisjointRead.atOffsets sp (by decide))
      (by have := h3.size; simp only [show (Codec.encode body.lockTime).length = 4 from rfl]; omega)
      (by decide) fun u4 h4 _ => ?_
    refine next (by decide) u4 t3.mem change (by rw [mem, Scan.read_eight]; rfl) ⟨h4, ?_⟩
    have := h3.size
    rw [List.length_append, show (Codec.encode body.lockTime).length = 4 from rfl]
    omega
  · refine Served.block (kindSite h.toPoint (h.live env) type zero) fun u hu => ?_
    obtain ⟨pc, top, kept, mem⟩ := hu
    cases valid : isValidHashType kind with
    | false =>
      rw [valid, ite_eq_right (by decide)] at pc
      exact bad valid u ⟨pc, top, kept, (h.stored pc top kept mem (by decide)).2⟩
    | true =>
      rw [valid, ite_eq_left rfl] at pc
      obtain ⟨h0, change⟩ := h.stored pc top kept mem (by decide)
      have env0 := env.within change (by decide)
      have ops0 := ops.after change (by decide)
      refine h0.copied env0 (typeSite h0.toPoint env0 ctx type) ((byte_copy _ _ _).trans
        (congrArg (fun x => [x]) (wide_low kind))) (fun t1 h1 => ?_) (by omega)
      refine h1.copied env0 (versionSite h1.toPoint (h1.live env0) ctx tx_
        (version.load ops.even (by decide))) (word_copy _ _ (x := body.version) (signed_field ?_))
        (fun t2 h2 => ?_) (by omega)
      · rw [version.keep h1.mem (by decide)]
        exact ops0.version
      refine h2.copied env0 (lockSite h2.toPoint (h2.live env0) ctx tx_
        (lock.load ops.even (by decide)) type) (word_copy _ _ (x := body.lockTime)
          (signed_field ?_)) (fun t3 h3 => ?_) (by omega)
      · rw [lock.keep h2.mem (by decide)]
        exact ops0.lockTime
      refine Served.block (anySite h3.toPoint (h3.live env0) rfl) fun t4 h4 => ?_
      refine next valid t4 u.mem change ?_ ⟨⟨h4.1, h4.2 ▸ h3.data⟩, h3.size⟩
      rw [mem, Scan.read_eight]

end BtcLean.Impl.ISA.RV64.SchnorrHash
