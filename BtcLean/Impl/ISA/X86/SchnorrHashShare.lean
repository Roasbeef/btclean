import BtcLean.Impl.ISA.X86.SchnorrHashShared

/-!
  # The fields shared by all inputs in the x86-64 Taproot signature hash

  This joins the writes of the cached hashes with the spend type.

  Checked claims:
  * The context receives the selected hashes and the spend type.
  * The slots hold what the later tests read.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Hasher
open CoreSha (library)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs cache coin data exec x y w : Word} {m l : Memory}
  {g : Nat → Word} {t : State} {post : State → Prop} {kind : UInt8} {i k : Nat} {body : TxBody}
  {outs : List TxOut} {out : TxOut} {bytes : List UInt8} {annex : Option (List UInt8)}
  {ext : Option ScriptPathExtension}

/-- Without ANYONECANPAY the four hashes over the inputs are appended. -/
private theorem every (env : Env routine p sp m)
    (cached : Prepared (user p) routine.zone sp m cache coin data i body outs out)
    (h : At sp fs m l (put g 15 w) bytes k (if anyoneCanPay kind then 539#64 else 955#64) t)
    (slots : Slots l sp kind) (flag : t.regs 11 = y) (index : t.regs 1 = x)
    (hx : resize false x = x) (hy : (y.truncate 8).zeroExtend 64 = y) (hashes : g 14 = cache)
    (room : k + 200 < 2 ^ 64)
    (next : ∀ u heap v, Slots heap sp kind → u.regs 11 = y → u.regs 1 = x →
      At sp fs m heap (put g 15 v) (bytes ++ everyInput body outs kind) (k + 128) 539#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  unfold everyInput at next
  cases any : anyoneCanPay kind with
  | true =>
    rw [any, ite_eq_left rfl] at h
    rw [any, ite_eq_left rfl, List.append_nil] at next
    exact next t l w slots flag index (h.weaken (by omega))
  | false =>
    rw [any, ite_eq_right (by decide)] at h
    rw [any, ite_eq_right (by decide)] at next
    have now := h.slots slots
    have run := prevoutsSite h.toPoint (h.live env) now.1 hashes
    rw [flag, index] at run
    obtain ⟨c28, c32, -, -, -⟩ := spilled_slots t.mem sp x y
    refine h.spillDirect env run (spilled_changes _ _ _ _) (cached.area.head 32 (by decide))
      cached.prevouts (fun t1 h1 => ?_) (by omega)
    refine h1.direct env (amountsSite h1.toPoint (h1.live env) rfl hashes)
      (cached.area.field 96 32 (by decide)) cached.amounts (fun t2 h2 => ?_) (by omega)
    refine h2.direct env (scriptsSite h2.toPoint (h2.live env) rfl hashes)
      (cached.area.field 128 32 (by decide)) cached.scripts (fun t3 h3 => ?_) (by omega)
    refine h3.direct env (sequencesSite h3.toPoint (h3.live env) rfl hashes)
      (cached.area.field 32 32 (by decide)) cached.sequences (fun t4 h4 => ?_) (by omega)
    refine Served.block (everyJump (h4.toPoint.rebase []) (h4.live env)) fun t5 h5 => ?_
    obtain ⟨pt, -, r11, r1⟩ := h5
    refine next t5 _ _ now.spill ?_ ?_ (by simpa only [List.append_assoc] using h4.same pt)
    · rw [r11, h4.slot, c28, hy]
    · rw [r1, h4.slot, c32, hx, hx]

/-- For DEFAULT and ALL the hash over the outputs is appended. -/
private theorem outputs (env : Env routine p sp m)
    (cached : Prepared (user p) routine.zone sp m cache coin data i body outs out)
    (valid : isValidHashType kind = true) (h : At sp fs m l g bytes k 539#64 t)
    (slots : Slots l sp kind) (flag : t.regs 11 = y) (index : t.regs 1 = x)
    (hx : resize false x = x) (hy : (y.truncate 8).zeroExtend 64 = y) (hashes : g 14 = cache)
    (room : k + 200 < 2 ^ 64)
    (next : ∀ u heap, Slots heap sp kind → u.regs 11 = y → u.regs 1 = x →
      At sp fs m heap g (bytes ++ everyOutput body kind) (k + 32) 550#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  refine Served.block (scopeTest (h.toPoint.rebase []) (h.live env) (h.slots slots).2.1)
    fun t1 h1 => ?_
  obtain ⟨pt, -, r11, r1⟩ := h1
  have h1 := h.same pt
  rw [flag] at r11
  rw [index] at r1
  rw [scope_one kind valid] at h1
  unfold everyOutput at next
  cases part : isNone kind || isSingle kind with
  | true =>
    rw [part, ite_eq_left rfl, List.append_nil] at next
    rw [part, Bool.not_true, ite_eq_right (by decide)] at h1
    exact next t1 l slots r11 r1 (h1.weaken (by omega))
  | false =>
    rw [part, ite_eq_right (by decide)] at next
    rw [part, Bool.not_false, ite_eq_left rfl] at h1
    have now := h1.slots slots
    have run := outputsSite h1.toPoint (h1.live env) now.1 hashes
    rw [r11, r1] at run
    obtain ⟨c28, c32, -, -, -⟩ := spilled_slots t1.mem sp x y
    refine h1.spillDirect env run (spilled_changes _ _ _ _) (cached.area.field 64 32 (by decide))
      cached.outputs (fun t2 h2 => ?_) (by omega)
    refine Served.block (outputsJump (h2.toPoint.rebase []) (h2.live env)) fun t3 h3 => ?_
    obtain ⟨pt, -, r11, r1⟩ := h3
    refine next t3 _ now.spill ?_ ?_ (h2.same pt)
    · rw [r11, h2.slot, c28, hy]
    · rw [r1, h2.slot, c32, hx, hx]

/-- The register holds the spend type of the reference. -/
private theorem spend_type (annex : Option (List UInt8)) (ext : Option ScriptPathExtension) :
    UInt8.ofBitVec ((spend ext.isSome annex.isSome).truncate 8) = spendType annex ext := by
  unfold spendType
  cases ext.isSome <;> cases annex.isSome <;> decide

/-- The version flag of the leaf. -/
abbrev flagged (b : Bool) : Word := if b then 1 else 0

/-- It fits in a byte. -/
theorem flagged_byte (b : Bool) : ((flagged b).truncate 8).zeroExtend 64 = flagged b := by
  cases b <;> decide

/-- From the header to the data of the signed input. -/
theorem shared (env : Env routine p sp m)
    (cached : Prepared (user p) routine.zone sp m cache coin data i body outs out)
    (given : ExecData (user p) routine.zone sp m exec i body annex ext)
    (valid : isValidHashType kind = true)
    (h : At sp fs m l (put g 15 w) bytes k (if anyoneCanPay kind then 539#64 else 955#64) t)
    (slots : Slots l sp kind) (flag : t.regs 11 = flagged ext.isSome) (index : t.regs 1 = x)
    (hx : resize false x = x) (hashes : g 14 = cache) (exec_ : g 12 = exec)
    (room : k + 400 < 2 ^ 64)
    (next : ∀ u heap, Slots heap sp kind →
      readLE heap (sp + 28#64) 1 = flagged annex.isSome → readLE heap (sp + 32#64) 4 = x →
      At sp fs m heap (put g 15 1)
        (bytes ++ everyInput body outs kind ++ everyOutput body kind ++ [spendType annex ext])
        (k + 161) 608#64 u → Served p (library p) post u) :
    Served p (library p) post t := by
  refine every env cached h slots flag index hx (flagged_byte _) hashes (by omega)
    fun t1 l1 v s1 a11 a1 h1 => ?_
  refine outputs env cached valid h1 s1 a11 a1 hx (flagged_byte _) hashes (by omega)
    fun t2 l2 s2 b11 b1 h2 => ?_
  have one := given.area.field 40 1 (by decide)
  have two := given.area.field 41 1 (by decide)
  have now := h2.slots s2
  have run := spendSite h2.toPoint (h2.live env) now.1 exec_ b11
    one.1 ((one.keep h2.mem (by decide)).trans given.checked)
    two.1 ((two.keep h2.mem (by decide)).trans given.present)
  rw [b1] at run
  obtain ⟨c28, c32, -, -, -⟩ := spilled_slots t2.mem sp x (flagged annex.isSome)
  refine h2.spillCopied env run (spilled_changes _ _ _ _)
    ((byte_copy _ _ _).trans (congrArg (fun x => [x]) (spend_type annex ext)))
    (fun t3 h3 => ?_) (by omega)
  exact next t3 _ now.spill (c28.trans (flagged_byte _)) (c32.trans hx) h3

end BtcLean.Impl.ISA.X86.SchnorrHash
