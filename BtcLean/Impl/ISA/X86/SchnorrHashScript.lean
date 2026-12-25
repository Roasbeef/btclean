import BtcLean.Impl.ISA.Core.Bip341.Leaf
import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.X86.SchnorrHashHeaded

/-!
  # The tapscript fields in x86-64 SignatureHashSchnorr

  For tapscript the routine appends the leaf hash, a zero key version and
  the position of the last code separator.

  Checked claims:
  * The context receives the script path extension exactly for tapscript.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Eval.WitnessHash (below saved saved_all)
open Hasher
open StackBlock (spots)
open CoreSha (library)
open VectorFrame (zeroAdd)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs exec : Word} {m l : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {k : Nat} {post : State → Prop}
  {bytes : List UInt8} {ext : Option Script.Sighash.ScriptPathExtension}

/-- The signature version selects the next block. -/
theorem versionTest {leaf : Bool} (h : Point routine sp fs m rs g 669#64 t)
    (env : Env routine p sp t.mem) (version : g 5 = if leaf then 3 else 2) :
    CheckedArrives p t (fun u => Point routine sp fs m rs g
      (if leaf then 674#64 else 772#64) u ∧ u.mem = t.mem) := by
  x86_open h env t as r f mem top kept df change code ex
  have r5 : r 5 = if leaf then 3 else 2 := (kept 5 (by decide)).trans version
  x86_block code
  simp only [r5]
  cases leaf <;>
    exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, top, by x86_kept kept with [], rfl, df, change⟩,
      rfl⟩

/-- The leaf hash is set and is passed to Write. RBX receives the address
of the context. -/
theorem leafSite (h : Point routine sp fs m rs g 674#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) (object : g 12 = exec)
    (flag : UserSpan p.readable exec 1) (hashed : readLE t.mem exec 1 = 1) :
    CheckedArrives p t (fun u => Call routine .write sp fs (put g 3 (sp + ctxAt)) t.mem
      (sp + ctxAt) 708#64 u ∧ u.regs 6 = exec + 1#64 ∧ u.regs 2 = 32#64) := by
  x86_open h env t as r f mem top kept df change code ex
  have r12 : r 12 = exec := (kept 12 (by decide)).trans object
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  replace hashed : readLE mem exec 1 = 1 := hashed
  x86_block code
  simp only [zeroAdd, VectorFrame.addZero, r12, hashed]
  refine ⟨flag, ?_⟩
  change CheckedArrives p ⟨here + 685#64, _, _, _, _⟩ _
  x86_block code
  simp only [top, zeroAdd, ctx, r12]
  refine ⟨env.load 8#64 8 (by decide), ?_⟩
  x86_call env top kept

/-- The key version is passed to Write. -/
theorem keySite (h : Point routine sp fs m rs g 708#64 t) (env : Env routine p sp t.mem)
    (ctx : g 3 = sp + ctxAt) :
    CheckedArrives p t (fun u => Call routine .write sp fs g (storeLE 1 t.mem (sp + 55#64) 0)
      (sp + ctxAt) 731#64 u ∧ u.regs 6 = sp + 55#64 ∧ u.regs 2 = BitVec.ofNat 64 1) := by
  x86_open h env t as r f mem top kept df change code ex
  have r3 : r 3 = sp + ctxAt := (kept 3 (by decide)).trans ctx
  x86_block code
  x86_store env code here coreAMD64SignatureHashSchnorr with [top, r3]
  x86_call env top kept

/-- The position of the code separator is passed to Write. -/
theorem placeSite (h : Point routine sp fs m rs g 731#64 t) (env : Env routine p sp t.mem)
    (ctx : readLE t.mem (sp + 8#64) 8 = sp + ctxAt) (object : g 12 = exec)
    (flag : UserSpan p.readable (exec + 33#64) 1) (placed : readLE t.mem (exec + 33#64) 1 = 1)
    (field : UserSpan p.readable (exec + 36#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp fs g
      (storeLE 4 t.mem (sp + 72#64) (resize false (readLE t.mem (exec + 36#64) 4))) (sp + ctxAt)
        772#64 u ∧ u.regs 6 = sp + 72#64 ∧ u.regs 2 = BitVec.ofNat 64 4) := by
  x86_open h env t as r f mem top kept df change code ex
  have r12 : r 12 = exec := (kept 12 (by decide)).trans object
  replace ctx : readLE mem (sp + 8) 8 = sp + ctxAt := ctx
  replace placed : readLE mem (exec + 33) 1 = 1 := placed
  x86_block code
  simp only [zeroAdd, r12, placed]
  refine ⟨flag, ?_⟩
  change CheckedArrives p ⟨here + 743#64, _, _, _, _⟩ _
  x86_block code
  simp only [top, zeroAdd, ctx, r12]
  refine ⟨field, env.load 8#64 8 (by decide), ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  x86_call env top kept

/-- The extension is appended for tapscript. -/
theorem extended (env : Env routine p sp m) (area : Foreign routine p sp exec 121)
    (fields : ∀ e, ext = some e → Leaf m exec e) (h : At sp fs m l g bytes k 669#64 t)
    (ctx : readLE l (sp + 8#64) 8 = sp + ctxAt) (object : g 12 = exec)
    (version : g 5 = if ext.isSome then 3 else 2) (room : k + 100 < 2 ^ 64)
    (next : ∀ u v, At sp fs m l (put g 3 v) (bytes ++ extension ext) (k + 37) 772#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  have head := area.head 1 (by decide)
  refine Served.block (versionTest (h.toPoint.rebase []) (h.live env) version) fun t1 h1 => ?_
  have h1 := h.same h1.1
  cases ext with
  | none =>
    refine next t1 (g 3) ?_
    rw [extension, List.append_nil, put_same]
    exact h1.weaken (by omega)
  | some e =>
    have leaf := fields e rfl
    have mark := area.field 33 1 (by decide)
    have place := area.field 36 4 (by decide)
    refine h1.direct env (leafSite h1.toPoint (h1.live env) (h1.slot.trans ctx) object head.1
      ((head.keep h1.mem (by decide)).trans leaf.hashed))
      (area.field 1 32 (by decide)) leaf.hash (fun t2 h2 => ?_) (by omega)
    refine h2.copied env (keySite h2.toPoint (h2.live env) rfl) (byte_copy _ _ _)
      (fun t3 h3 => ?_) (by omega)
    refine h3.copied env (placeSite h3.toPoint (h3.live env) (h3.slot.trans ctx) object mark.1
      ((mark.keep h3.mem (by decide)).trans leaf.placed) place.1)
      (word_copy _ _ (x := e.codeSeparatorPosition) (half_field ?_)) (fun t4 h4 => ?_) (by omega)
    · rw [place.keep h3.mem (by decide)]
      exact leaf.position
    refine next t4 (sp + ctxAt) ?_
    have zero : e.encode = e.tapleafHash.bytes ++ [0] ++ Codec.encode e.codeSeparatorPosition := by
      rw [Script.Sighash.ScriptPathExtension.encode, leaf.version,
        List.append_assoc]
      rfl
    rw [extension, zero, ← List.append_assoc, ← List.append_assoc]
    exact h4

end BtcLean.Impl.ISA.X86.SchnorrHash
