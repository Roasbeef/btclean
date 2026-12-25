import BtcLean.Impl.ISA.Core.Bip341.LocalCopy
import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.RV64.SchnorrHashStage
import BtcLean.Impl.ISA.RV64.SchnorrHashEntry

/-!
  # The tagged context of RV64 SignatureHashSchnorr

  Core has a global context that has absorbed the tag prefix. The routine
  copies its 104 bytes to the frame and writes the epoch byte.

  Checked claims:
  * The main context holds the message of the global context and a zero
    byte.
-/

namespace BtcLean.Impl.ISA.RV64.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open Core.Sha (Buffered seeded contextWords seeded_changes seeded_copy)
open Core.Bip341 (byte_copy)
open Eval.WitnessHash (below saved_all)
open scoped Eval.WitnessHash
open Hasher
open StackBlock (spots spots_mono)
open CoreSha (library saved)

set_option maxRecDepth 65536

variable {p : Permissions} {sp : Word} {m : Memory} {g : Nat → Word} {bytes : List UInt8} {k : Nat}
  {t : State} {post : State → Prop}

/-- The global context for the TapSighash tag. -/
abbrev tagged : Word := coreRV64HasherTapSighash

/-- The global context is copied in three rounds of four words and one
more word. -/
theorem seedSite {rs : List (Word × Nat)} (h : Point routine sp m rs g 180#64 t)
    (env : Env routine p sp t.mem) (source : Foreign routine p sp tagged 104) :
    CheckedArrives p t (fun u => u.pc = here + 242#64 ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = put g 24 (sp + ctxAt) j) ∧ u.mem = seeded t.mem sp ctxAt tagged ∧
      u.regs 11 = sp + 28#64 ∧ u.regs 12 = 1#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHashSchnorr mem := env.text.1
  have ex := env.text.2
  have at_ : tagged = here + BitVec.ofNat 64 7082384 := by decide
  have away (o : Nat) (fits : o + 8 ≤ 104) :
      Foreign routine p sp (here + BitVec.ofNat 64 (7082384 + o)) 8 := by
    have := source.field o 8 fits
    rwa [at_, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have access (o : Nat) (fits : o + 8 ≤ 104) (even : o % 8 = 0) :
      DataAccess p.readable (here + BitVec.ofNat 64 (7082384 + o)) 8 := by
    refine ⟨?_, (away o fits).1⟩
    rw [BitVec.toNat_add, BitVec.toNat_ofNat, show here.toNat = 6619376 by rfl]
    omega
  have w4 : Foreign routine p sp (here + 7082416#64) 8 := away 32 (by decide)
  have w5 : Foreign routine p sp (here + 7082424#64) 8 := away 40 (by decide)
  have w6 : Foreign routine p sp (here + 7082432#64) 8 := away 48 (by decide)
  have w7 : Foreign routine p sp (here + 7082440#64) 8 := away 56 (by decide)
  have w8 : Foreign routine p sp (here + 7082448#64) 8 := away 64 (by decide)
  have w9 : Foreign routine p sp (here + 7082456#64) 8 := away 72 (by decide)
  have w10 : Foreign routine p sp (here + 7082464#64) 8 := away 80 (by decide)
  have w11 : Foreign routine p sp (here + 7082472#64) 8 := away 88 (by decide)
  have w12 : Foreign routine p sp (here + 7082480#64) 8 := away 96 (by decide)
  rv_window code ex
  refine ⟨access 0 (by decide) (by decide), access 8 (by decide) (by decide),
    access 16 (by decide) (by decide), access 24 (by decide) (by decide), ?_⟩
  rv_store env code ex here coreRV64SignatureHashSchnorr with
    [top, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rv_window code ex
  refine ⟨access 32 (by decide) (by decide), access 40 (by decide) (by decide),
    access 48 (by decide) (by decide), access 56 (by decide) (by decide), ?_⟩
  simp (disch := decide) only [skip w4, skip w5, skip w6, skip w7]
  rv_store env code ex here coreRV64SignatureHashSchnorr with
    [top, BitVec.add_assoc, BitVec.reduceAdd]
  simp only [BitVec.reduceNeg, BitVec.reduceAdd]
  rv_window code ex
  refine ⟨access 64 (by decide) (by decide), access 72 (by decide) (by decide),
    access 80 (by decide) (by decide), access 88 (by decide) (by decide), ?_⟩
  simp (disch := decide) only [skip w8, skip w9, skip w10, skip w11]
  rv_store env code ex here coreRV64SignatureHashSchnorr with
    [top, BitVec.add_assoc, BitVec.reduceAdd]
  rv_window code ex
  refine ⟨access 96 (by decide) (by decide), ?_⟩
  simp (disch := decide) only [skip w12]
  refine Env.put env code (by decide) fun _ => ?_
  refine ⟨_, .refl, rfl, top, by rv_writes kept with [put_apply], ?_,
    congrArg (· + 28) top, rfl⟩
  have from_ (o : Word) : tagged + o = here + (7082384#64 + o) := by
    rw [at_, BitVec.add_assoc]
  simp only [seeded, contextWords, List.foldl_cons, List.foldl_nil, from_, BitVec.add_zero,
    BitVec.ofNat_eq_ofNat, BitVec.reduceAdd]
  rfl

/-- The epoch byte is passed to Write. -/
theorem epochSite {rs : List (Word × Nat)} (h : Point routine sp m rs g 242#64 t)
    (env : Env routine p sp t.mem) (ctx : g 24 = sp + ctxAt) (a1 : t.regs 11 = sp + 28#64)
    (a2 : t.regs 12 = 1#64) :
    CheckedArrives p t (fun u => Call routine .write sp g (storeLE 1 t.mem (sp + 28#64) 0)
      (sp + ctxAt) 252#64 u ∧ u.regs 11 = sp + 28#64 ∧ u.regs 12 = 1#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHashSchnorr mem := env.text.1
  have ex := env.text.2
  have r24 : r 24 = sp + ctxAt := (kept 24 (by decide)).trans ctx
  rv_window code ex
  rv_store env code ex here coreRV64SignatureHashSchnorr with
    [top, BitVec.add_assoc, BitVec.reduceAdd]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r24, by rv_saved kept⟩, a1, a2⟩

/-- After the epoch byte the main context holds the prefix and a zero
byte. -/
theorem opened (env : Env routine p sp m) (h : Point routine sp m [] g 180#64 t)
    (source : Foreign routine p sp tagged 104) (data : Buffered m tagged bytes)
    (size : bytes.length ≤ k) (room : k + 4 < 2 ^ 64)
    (next : ∀ u, At sp m (put g 24 (sp + ctxAt)) (bytes ++ [0]) (k + 1) 252#64 u →
      Served p (library p) post u) :
    Served p (library p) post t := by
  have same : t.mem = m := funext fun x => h.mem x (by simp [Outside])
  refine Served.block (seedSite h (same ▸ env) source) fun u hu => ?_
  obtain ⟨pc, top, kept, mem, a1, a2⟩ := hu
  rw [same] at mem
  have change : Changes (spots sp writing) m u.mem := by
    rw [mem]
    exact spots_mono (seeded_changes _ _ _ _) (by simp [writing])
  have copy : Buffered u.mem (sp + ctxAt) bytes := by
    rw [mem]
    exact data.moved (seeded_copy _ _ _ _)
  have at_ : At sp m (put g 24 (sp + ctxAt)) bytes k 242#64 u :=
    ⟨⟨⟨pc, top, kept, change⟩, copy⟩, size⟩
  exact at_.copied env (epochSite at_.toPoint (at_.live env) rfl a1 a2) (byte_copy _ _ _) next room

end BtcLean.Impl.ISA.RV64.SchnorrHash
