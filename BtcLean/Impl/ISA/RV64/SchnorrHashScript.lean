import BtcLean.Impl.ISA.Core.Bip341.ExecData
import BtcLean.Impl.ISA.Core.Bip341.LocalCopy
import BtcLean.Impl.ISA.Core.Bip341.Message
import BtcLean.Impl.ISA.RV64.SchnorrHashHeaded
import BtcLean.Impl.ISA.RV64.WitnessHashFields

/-!
  # The tapscript fields in RV64 SignatureHashSchnorr

  For a tapscript signature the routine writes the leaf hash, the zero key
  version and the position of the last code separator. The signature
  version decides it.


  Checked claims:
  * The context receives the BIP342 extension exactly for tapscript.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Script.Sighash.Taproot BtcLean.Serialize
open Core.Bip341
open Eval.WitnessHash (below saved_all signed signed_eq)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots spots_mono)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp exec : Word} {m : Memory} {g : Nat → Word}
  {rs : List (Word × Nat)} {t : State} {k : Nat} {post : State → Prop}
  {bytes : List UInt8} {ext : Option Script.Sighash.ScriptPathExtension}

/-- The signature version selects the next block. For tapscript the leaf
hash is set. -/
theorem versionTest {leaf : Bool} (h : Point routine sp m rs g 414#64 t)
    (env : Env routine p sp t.mem) (version : g 9 = if leaf then 3 else 2)
    (object : g 19 = exec) (flag : DataAccess p.readable exec 1)
    (hashed : leaf = true → readLE t.mem exec 1 = 1) :
    CheckedArrives p t (fun u => Point routine sp m rs g
      (if leaf then 428#64 else 482#64) u ∧ u.mem = t.mem) := by
  schnorr_open h env t as r mem top kept change code ex
  have r9 : r 9 = if leaf then 3 else 2 := (kept 9 (by decide)).trans version
  have r19 : r 19 = exec := (kept 19 (by decide)).trans object
  replace hashed : leaf = true → readLE mem exec 1 = 1 := hashed
  rv_window code ex
  simp only [r9]
  cases leaf
  · simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩
  · simp (config := { decide := true }) only [↓reduceIte]
    rv_window code ex
    simp only [r19, hashed rfl]
    refine ⟨flag, ?_⟩
    simp (config := { decide := true }) only [↓reduceIte]
    exact ⟨_, .refl, ⟨rfl, top, by rv_saved kept, change⟩, rfl⟩

/-- The leaf hash is passed to Write. -/
theorem leafSite (h : Point routine sp m rs g 428#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (object : g 19 = exec) :
    CheckedArrives p t (fun u => Call routine .write sp g t.mem (sp + ctxAt) 442#64 u ∧
      u.regs 11 = exec + 1#64 ∧ u.regs 12 = 32#64) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r19 : r 19 = exec := (kept 19 (by decide)).trans object
  rv_window code ex
  simp only [r19]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The key version is passed to Write. -/
theorem keySite (h : Point routine sp m rs g 442#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) :
    CheckedArrives p t (fun u => Call routine .write sp g (storeLE 1 t.mem (sp + 31#64) 0)
      (sp + ctxAt) 458#64 u ∧ u.regs 11 = sp + 31#64 ∧ u.regs 12 = BitVec.ofNat 64 1) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  rv_window code ex
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The position of the code separator is passed to Write. -/
theorem placeSite (h : Point routine sp m rs g 458#64 t) (env : Env routine p sp t.mem)
    (ctx : g 24 = sp + ctxAt) (object : g 19 = exec)
    (flag : DataAccess p.readable (exec + 33#64) 1) (placed : readLE t.mem (exec + 33#64) 1 = 1)
    (field : DataAccess p.readable (exec + 36#64) 4) :
    CheckedArrives p t (fun u => Call routine .write sp g
      (storeLE 4 t.mem (sp + 48#64) (signed (readLE t.mem (exec + 36#64) 4))) (sp + ctxAt)
        482#64 u ∧ u.regs 11 = sp + 48#64 ∧ u.regs 12 = BitVec.ofNat 64 4) := by
  schnorr_open h env t as r mem top kept change code ex
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  have r19 : r 19 = exec := (kept 19 (by decide)).trans object
  replace placed : readLE mem (exec + 33) 1 = 1 := placed
  rv_window code ex
  simp only [r19, placed]
  refine ⟨flag, ?_⟩
  simp (config := { decide := true }) only [↓reduceIte]
  rv_window code ex
  simp only [r19, signed_eq]
  refine ⟨field, ?_⟩
  rv_store env code ex here coreRV64SignatureHashSchnorr with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, rfl, rfl⟩

/-- The extension is appended for tapscript. -/
theorem extended (env : Env routine p sp m) (area : Foreign routine p sp exec 121)
    (even : exec.toNat % 8 = 0) (fields : ∀ e, ext = some e → Leaf m exec e)
    (h : At sp m g bytes k 414#64 t) (ctx : g 24 = sp + ctxAt) (object : g 19 = exec)
    (version : g 9 = if ext.isSome then 3 else 2) (room : k + 100 < 2 ^ 64)
    (next : ∀ u, At sp m g (bytes ++ extension ext) (k + 37) 482#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  have head := area.head 1 (by decide)
  refine Served.block (versionTest h.toPoint (h.live env) version object
    ⟨Nat.mod_one _, head.1⟩ fun some => ?_) fun t1 h1 => ?_
  · obtain ⟨e, at_⟩ := Option.isSome_iff_exists.mp some
    exact (head.keep h.mem (by decide)).trans (fields e at_).hashed
  cases ext with
  | none =>
    have at_ : At sp m g bytes k 482#64 t1 := ⟨⟨h1.1, h1.2 ▸ h.data⟩, h.size⟩
    refine next t1 ?_
    rw [extension, List.append_nil]
    exact at_.weaken (by omega)
  | some e =>
    have at_ : At sp m g bytes k 428#64 t1 := ⟨⟨h1.1, h1.2 ▸ h.data⟩, h.size⟩
    have leaf := fields e rfl
    have mark := area.field 33 1 (by decide)
    have place := area.field 36 4 (by decide)
    refine at_.direct env (leafSite at_.toPoint (at_.live env) ctx object)
      (area.field 1 32 (by decide)) leaf.hash (fun t2 h2 => ?_) (by omega)
    refine h2.copied env (keySite h2.toPoint (h2.live env) ctx) (byte_copy _ _ _)
      (fun t3 h3 => ?_) (by omega)
    refine h3.copied env (placeSite h3.toPoint (h3.live env) ctx object ⟨Nat.mod_one _, mark.1⟩
      ((mark.keep h3.mem (by decide)).trans leaf.placed) (place.load even (by decide)))
      (word_copy _ _ (x := e.codeSeparatorPosition) (signed_field ?_)) (fun t4 h4 => ?_) (by omega)
    · rw [place.keep h3.mem (by decide)]
      exact leaf.position
    refine next t4 ?_
    have zero : e.encode = e.tapleafHash.bytes ++ [0] ++ Codec.encode e.codeSeparatorPosition := by
      rw [Script.Sighash.ScriptPathExtension.encode, leaf.version,
        List.append_assoc]
      rfl
    rw [extension, zero, ← List.append_assoc, ← List.append_assoc]
    exact h4

end BtcLean.Impl.ISA.RV64.SchnorrHash
