import BtcLean.Impl.ISA.X86.SchnorrHashHeader

/-!
  # The header fields of the x86-64 Taproot signature hash

  This joins the hash type tests and the writes of the first fields, for
  both copies of the code.

  Checked claims:
  * The context receives the hash type, the version and the lock time.
  * The slots hold the output type and the hash type.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Hasher
open StackBlock (spots spots_mono spotStore)
open CoreSha (library)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs tx row x y : Word} {m l : Memory} {g : Nat → Word} {t : State}
  {post : State → Prop} {kind : UInt8} {i k : Nat} {body : TxBody} {input : TxIn}
  {bytes : List UInt8}

/-- The low half of a loaded field is the field. -/
theorem half_field {heap : Memory} {a : Word} {v : UInt32}
    (h : (readLE heap a 4).truncate 32 = v.toBitVec) :
    (resize false (readLE heap a 4)).truncate 32 = v.toBitVec := by
  rw [← h]
  simp [resize]

/-- An update with the current value has no effect. -/
theorem put_same (g : Nat → Word) (j : Nat) : put g j (g j) = g := by
  funext i
  rw [put_apply]
  split
  · next h => rw [h]
  · rfl

/-- The byte of a register that holds the hash type. -/
theorem kind_byte {w : Word} (h : w.truncate 8 = kind.toBitVec) :
    UInt8.ofBitVec (w.truncate 8) = kind := by rw [h]

/-- The DEFAULT copy of the header. -/
private theorem default (env : Env routine p sp m)
    (ops : Operands (user p) routine.zone sp m tx row i body input)
    (h : At sp fs m l g bytes k 848#64 t) (ctx : readLE l (sp + 8#64) 8 = sp + ctxAt)
    (flag : t.regs 11 = y) (index : t.regs 1 = x) (hx : resize false x = x)
    (hy : (y.truncate 8).zeroExtend 64 = y) (tx_ : g 3 = tx) (room : k + 100 < 2 ^ 64)
    (next : ∀ u heap, Slots heap sp 0 → u.regs 11 = y → u.regs 1 = x →
      At sp fs m heap (put g 15 (sp + ctxAt))
        (bytes ++ [0] ++ Codec.encode body.version ++ Codec.encode body.lockTime) (k + 9)
        955#64 u → Served p (library p) post u) :
    Served p (library p) post t := by
  have version := ops.header.field 48 4 (by decide)
  have lock := ops.header.field 52 4 (by decide)
  have run := zeroTypeSite h.toPoint (h.live env) (h.slot.trans ctx)
  rw [flag, index] at run
  refine h.spillCopied env run (spilled_changes _ _ _ _) (byte_copy _ _ _) (fun t1 h1 => ?_)
    (by omega)
  refine h1.copied env (zeroVersionSite h1.toPoint (h1.live env) rfl tx_ version.1)
    (word_copy _ _ (x := body.version) (half_field ?_)) (fun t2 h2 => ?_) (by omega)
  · rw [version.keep h1.mem (by decide)]
    exact ops.version
  refine h2.copied env (zeroLockSite h2.toPoint (h2.live env) rfl tx_ lock.1)
    (word_copy _ _ (x := body.lockTime) (half_field ?_)) (fun t3 h3 => ?_) (by omega)
  · rw [lock.keep h2.mem (by decide)]
    exact ops.lockTime
  refine Served.block (zeroAnySite h3.toPoint (h3.live env)) fun t4 h4 => ?_
  obtain ⟨pc, top, tls, df, kept, mem, r11, r1⟩ := h4
  obtain ⟨s28, s32, s8, -, -⟩ := spilled_slots t.mem sp x y
  have change : Changes (spots sp spilling) t3.mem t4.mem := mem ▸
    (spotStore (r := (24#64, 24)) (by simp [spilling]) (by decide) _ _).trans
      (spotStore (r := (24#64, 24)) (by simp [spilling]) (by decide) _ _)
  have at_ := h3.moved ⟨pc, top, kept, tls, df, change⟩
  refine next t4 _ ⟨?_, ?_, ?_⟩ ?_ ?_ at_
  · rw [mem]
    simp (disch := decide) only [DisjointRead.read_field]
    exact (h3.slot.trans s8).trans (h.slot.trans ctx)
  · rw [mem]
    simp (disch := decide) only [DisjointRead.read_field, load1]
    rfl
  · rw [mem, load1]
    rfl
  · rw [r11, h3.slot, s28, hy]
  · rw [r1, h3.slot, s32, hx, hx]

/-- The four header fields after the epoch byte. A hash type that BIP341
does not define leads to the return of false. The index and the version
flag are back in registers. -/
theorem headed (env : Env routine p sp m)
    (ops : Operands (user p) routine.zone sp m tx row i body input)
    (h : At sp fs m l g bytes k 380#64 t) (ctx : readLE l (sp + 8#64) 8 = sp + ctxAt)
    (flag : readLE l (sp + 27#64) 1 = y) (index : readLE l (sp + 28#64) 4 = x)
    (hx : resize false x = x) (hy : (y.truncate 8).zeroExtend 64 = y) (tx_ : g 3 = tx)
    (type : (g 15).truncate 8 = kind.toBitVec) (room : k + 100 < 2 ^ 64)
    (bad : isValidHashType kind = false → ∀ u, Point routine sp fs m (spots sp working) g 172#64 u →
      Served p (library p) post u)
    (next : isValidHashType kind = true → ∀ u heap w, Slots heap sp kind → u.regs 11 = y →
      u.regs 1 = x → At sp fs m heap (put g 15 w)
        (bytes ++ [kind] ++ Codec.encode body.version ++ Codec.encode body.lockTime) (k + 9)
        (if anyoneCanPay kind then 539#64 else 955#64) u → Served p (library p) post u) :
    Served p (library p) post t := by
  have version := ops.header.field 48 4 (by decide)
  have lock := ops.header.field 52 4 (by decide)
  refine Served.block (kindSite (h.toPoint.rebase []) (h.live env) type) fun t0 h0 => ?_
  obtain ⟨pt, mem0, r11, r1⟩ := h0
  have h0 := h.same pt
  rw [h.slot, flag] at r11
  rw [h.slot, index, hx] at r1
  by_cases zero : kind = 0
  · subst zero
    exact default env ops h0 ctx r11 r1 hx hy tx_ room fun u heap s a b at_ =>
      next (by decide) u heap _ s a b at_
  · rw [show (kind == 0) = false by simpa using zero, ite_eq_right (by decide)] at h0
    refine Served.block (scopeSite h0.toPoint (h0.live env) type zero) fun t1 h1 => ?_
    obtain ⟨pc, top, tls, df, kept, b11, b1, v, slot, mem⟩ := h1
    have change : Changes (spots sp spilling) t0.mem t1.mem :=
      mem ▸ spotStore (r := (24#64, 24)) (by simp [spilling]) (by decide) _ _
    cases valid : isValidHashType kind with
    | false =>
      rw [valid, ite_eq_right (by decide)] at pc
      exact bad valid t1 ⟨pc, top, kept, tls, df,
        h0.mem.trans (spots_mono change fun _ mem => List.mem_append_left _ mem)⟩
    | true =>
      rw [valid, ite_eq_left rfl] at pc
      have h1 := h0.moved ⟨pc, top, kept, tls, df, change⟩
      have s8 : readLE t1.mem (sp + 8#64) 8 = sp + ctxAt := by
        rw [mem]
        simp (disch := decide) only [DisjointRead.read_field]
        exact h0.slot.trans ctx
      have s27 : readLE t1.mem (sp + 27#64) 1 = scope kind := by rw [mem, load1, slot]
      have run := typeSite h1.toPoint (h1.live env) s8
      rw [b11, b1, r11, r1] at run
      obtain ⟨c28, c32, c8, c27, -⟩ := spilled_slots t1.mem sp x y
      refine h1.spillCopied env run (spilled_changes _ _ _ _) ((byte_copy _ _ _).trans
        (congrArg (fun x => [x]) (kind_byte type))) (fun t2 h2 => ?_) (by omega)
      refine h2.copied env (versionSite h2.toPoint (h2.live env) (h2.slot.trans (c8.trans s8)) tx_
        version.1) (word_copy _ _ (x := body.version) (half_field ?_)) (fun t3 h3 => ?_) (by omega)
      · rw [version.keep h2.mem (by decide)]
        exact ops.version
      refine h3.copied env (lockSite h3.toPoint (h3.live env) (h3.slot.trans (c8.trans s8)) tx_
        lock.1) (word_copy _ _ (x := body.lockTime) (half_field ?_)) (fun t4 h4 => ?_) (by omega)
      · rw [lock.keep h3.mem (by decide)]
        exact ops.lockTime
      refine Served.block (anySite h4.toPoint (h4.live env) type) fun t5 h5 => ?_
      obtain ⟨pc, top, tls, df, kept, mem, d11, d1⟩ := h5
      have change : Changes (spots sp spilling) t4.mem t5.mem :=
        mem ▸ spotStore (r := (24#64, 24)) (by simp [spilling]) (by decide) _ _
      have h5 := h4.moved ⟨pc, top, kept, tls, df, change⟩
      refine next valid t5 _ (g 15) ⟨?_, ?_, ?_⟩ ?_ ?_ (by rwa [put_same])
      · rw [mem]
        simp (disch := decide) only [DisjointRead.read_field]
        exact h4.slot.trans (c8.trans s8)
      · rw [mem]
        simp (disch := decide) only [DisjointRead.read_field]
        exact h4.slot.trans (c27.trans s27)
      · rw [mem, load1, type]
      · rw [d11, h4.slot, c28, hy]
      · rw [d1, h4.slot, c32, hx, hx]

end BtcLean.Impl.ISA.X86.SchnorrHash
