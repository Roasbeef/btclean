import BtcLean.Impl.ISA.RV64.SchnorrHashShared

/-!
  # The fields shared by all inputs in the RV64 Taproot signature hash

  This joins the writes of the cached hashes with the spend type.

  Checked claims:
  * The context receives the selected hashes and the spend type.
  * Both local slots hold what the later tests read.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put)
open BtcLean.Script.Sighash
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Hasher
open StackBlock (spots clearSpot)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp cache coin data exec : Word} {m : Memory} {g : Nat → Word}
  {t : State} {post : State → Prop} {kind : UInt8} {i k : Nat} {body : TxBody}
  {outs : List TxOut} {out : TxOut} {bytes : List UInt8} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension}

/-- Without ANYONECANPAY the four hashes over the inputs are appended. -/
private theorem every (env : Env routine p sp m)
    (cached : Prepared p.readable routine.zone sp m cache coin data i body outs out)
    (h : At sp m g bytes k (if anyoneCanPay kind then 338#64 else 572#64) t)
    (ctx : g 24 = sp + ctxAt) (hashes : g 18 = cache) (room : k + 200 < 2 ^ 64)
    (next : ∀ u, At sp m g (bytes ++ everyInput body outs kind) (k + 128) 338#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  unfold everyInput at next
  cases any : anyoneCanPay kind with
  | true =>
    rw [any, ite_eq_left rfl] at h
    rw [any, ite_eq_left rfl, List.append_nil] at next
    exact next t (h.weaken (by omega))
  | false =>
    rw [any, ite_eq_right (by decide)] at h
    rw [any, ite_eq_right (by decide)] at next
    refine h.direct env (prevoutsSite h.toPoint (h.live env) ctx hashes)
      (cached.area.head 32 (by decide)) cached.prevouts (fun t1 h1 => ?_) (by omega)
    refine h1.direct env (amountsSite h1.toPoint (h1.live env) ctx hashes)
      (cached.area.field 96 32 (by decide)) cached.amounts (fun t2 h2 => ?_) (by omega)
    refine h2.direct env (scriptsSite h2.toPoint (h2.live env) ctx hashes)
      (cached.area.field 128 32 (by decide)) cached.scripts (fun t3 h3 => ?_) (by omega)
    refine h3.direct env (sequencesSite h3.toPoint (h3.live env) ctx hashes)
      (cached.area.field 32 32 (by decide)) cached.sequences (fun t4 h4 => ?_) (by omega)
    refine Served.block (everyJump h4.toPoint (h4.live env)) fun t5 h5 => ?_
    refine next t5 ⟨⟨h5.1, ?_⟩, ?_⟩
    · rw [h5.2]
      simpa only [List.append_assoc] using h4.data
    · simpa only [List.append_assoc] using h4.size

/-- For DEFAULT and ALL the hash over the outputs is appended. -/
private theorem outputs (env : Env routine p sp m)
    (cached : Prepared p.readable routine.zone sp m cache coin data i body outs out)
    (valid : isValidHashType kind = true) (slot : readLE m (sp + 0#64) 8 = scope kind)
    (h : At sp m g bytes k 338#64 t)
    (ctx : g 24 = sp + ctxAt) (hashes : g 18 = cache) (room : k + 200 < 2 ^ 64)
    (next : ∀ u, At sp m g (bytes ++ everyOutput body kind) (k + 32) 346#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  refine Served.block (scopeSite h.toPoint (h.live env)
    ((h.mem.read (clearSpot sp 0#64 8 (by decide))).trans slot)) fun t1 h1 => ?_
  rw [scope_one kind valid] at h1
  unfold everyOutput at next
  cases part : isNone kind || isSingle kind with
  | true =>
    rw [part, ite_eq_left rfl, List.append_nil] at next
    rw [part, Bool.not_true, ite_eq_right (by decide)] at h1
    exact next t1 ⟨⟨h1.1, h1.2 ▸ h.data⟩, h.size.trans (by omega)⟩
  | false =>
    rw [part, ite_eq_right (by decide)] at next
    rw [part, Bool.not_false, ite_eq_left rfl] at h1
    have h1' : At sp m g bytes k 814#64 t1 := ⟨⟨h1.1, h1.2 ▸ h.data⟩, h.size⟩
    refine h1'.direct env (outputsSite h1'.toPoint (h1'.live env) ctx hashes)
      (cached.area.field 64 32 (by decide)) cached.outputs (fun t2 h2 => ?_) (by omega)
    refine Served.block (outputsJump h2.toPoint (h2.live env)) fun t3 h3 => ?_
    exact next t3 ⟨⟨h3.1, h3.2 ▸ h2.data⟩, h2.size⟩

/-- The register holds the spend type of the reference. -/
private theorem spend_type (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) :
    UInt8.ofBitVec ((spend ext.isSome annex.isSome).truncate 8) = spendType annex ext := by
  unfold spendType
  cases ext.isSome <;> cases annex.isSome <;> decide

/-- From the header to the data of the signed input. -/
theorem shared (env : Env routine p sp m)
    (cached : Prepared p.readable routine.zone sp m cache coin data i body outs out)
    (given : ExecData p.readable routine.zone sp m exec i body annex ext)
    (valid : isValidHashType kind = true) (slot : readLE m (sp + 0#64) 8 = scope kind)
    (h : At sp m g bytes k (if anyoneCanPay kind then 338#64 else 572#64) t)
    (ctx : g 24 = sp + ctxAt) (hashes : g 18 = cache) (exec_ : g 19 = exec)
    (flag : g 25 = if ext.isSome then 1 else 0) (room : k + 400 < 2 ^ 64)
    (next : ∀ u heap, Changes (spots sp working) m heap →
      readLE heap (sp + 0#64) 8 = scope kind →
      readLE heap (sp + 8#64) 8 = (if annex.isSome then 1 else 0) →
      At sp heap (put (put g 27 1) 25 (spend ext.isSome annex.isSome))
        (bytes ++ everyInput body outs kind ++ everyOutput body kind ++ [spendType annex ext])
        (k + 161) 384#64 u → Served p (library p) post u) :
    Served p (library p) post t := by
  refine every env cached h ctx hashes (by omega) fun t1 h1 => ?_
  refine outputs env cached valid slot h1 ctx hashes (by omega) fun t2 h2 => ?_
  have one := given.area.field 40 1 (by decide)
  have two := given.area.field 41 1 (by decide)
  refine Served.block (annexSite h2.toPoint (h2.live env) ctx exec_ flag
    ⟨Nat.mod_one _, one.1⟩ ((one.keep h2.mem (by decide)).trans given.checked)
    ⟨Nat.mod_one _, two.1⟩ ((two.keep h2.mem (by decide)).trans given.present)) fun t3 h3 => ?_
  obtain ⟨pc, top, kept, mem, a0, a1, a2⟩ := h3
  obtain ⟨at_, change⟩ := h2.stored pc top kept mem (by decide)
  have env3 := env.within change (by decide)
  refine at_.copied env3 (spendSite at_.toPoint env3 rfl a0 a1 a2)
    ((byte_copy _ _ _).trans (congrArg (fun x => [x]) (spend_type annex ext)))
    (fun t4 h4 => ?_) (by omega)
  refine next t4 t3.mem change ?_ (by rw [mem, Scan.read_eight]) h4
  rw [mem, (DisjointRead.atOffsets sp (by decide)).read_store]
  exact (h2.mem.read (clearSpot sp 0#64 8 (by decide))).trans slot

end BtcLean.Impl.ISA.RV64.SchnorrHash
