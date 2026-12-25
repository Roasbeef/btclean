import BtcLean.Impl.ISA.Core.ShaCopy
import BtcLean.Impl.ISA.X86.SchnorrHashStage

/-!
  # The tagged context of x86-64 SignatureHashSchnorr

  The routine copies the global context for the TapSighash tag to its
  frame in six vectors and one word. It then writes the epoch byte.

  Checked claims:
  * The local context represents the message of the global context and the
    epoch byte.
-/

namespace BtcLean.Impl.ISA.X86.SchnorrHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open Core.Bip341
open Core.Sha (Buffered)
open Eval.WitnessHash (below saved)
open Hasher
open StackBlock (spots spots_mono)
open ShaReply (argument)
open CoreSha (library)

set_option maxRecDepth 65536

variable {p : Permissions} {sp fs : Word} {m : Memory} {g : Nat → Word} {bytes : List UInt8}
  {k : Nat} {t : State} {post : State → Prop} {rs : List (Word × Nat)}

/-- The global context for the TapSighash tag. -/
abbrev tagged : Word := coreAMD64HasherTapSighash

/-- The frame after the copy of the context. The four slots hold the
index `x`, the version flag `y`, the epoch byte and the address of the
copy. -/
def seeded (m : Memory) (sp x y : Word) : Memory :=
  let w (o : Word) := readLE m (tagged + o) 8
  let m := storeLE 4 m (sp + 28#64) x
  let m := storeLE 8 m (sp + 240#64) (w 96)
  let m := storeLE 1 m (sp + 27#64) y
  let m := storeLE 1 m (sp + 52#64) 0
  let m := storeLE 8 m (sp + 8#64) (sp + ctxAt)
  let m := storeLE 8 (storeLE 8 m (sp + 144#64) (w 0)) (sp + 152#64) (w 8)
  let m := storeLE 8 (storeLE 8 m (sp + 160#64) (w 16)) (sp + 168#64) (w 24)
  let m := storeLE 8 (storeLE 8 m (sp + 176#64) (w 32)) (sp + 184#64) (w 40)
  let m := storeLE 8 (storeLE 8 m (sp + 192#64) (w 48)) (sp + 200#64) (w 56)
  let m := storeLE 8 (storeLE 8 m (sp + 208#64) (w 64)) (sp + 216#64) (w 72)
  storeLE 8 (storeLE 8 m (sp + 224#64) (w 80)) (sp + 232#64) (w 88)

/-- The global context is copied in six vectors and one word. The epoch
byte is passed to Write. -/
theorem seedSite (h : Point routine sp fs m rs g 224#64 t)
    (env : Env routine p sp t.mem) (source : Foreign routine p sp tagged 104) :
    CheckedArrives p t (fun u => Call routine .write sp fs g
      (seeded t.mem sp (t.regs 1) (t.regs 11)) (sp + ctxAt) 380#64 u ∧
        u.regs 6 = sp + 52#64 ∧ u.regs 2 = BitVec.ofNat 64 1) := by
  x86_open h env t as r f mem top kept df change code ex
  have at_ : tagged = here + BitVec.ofNat 64 7982304 := by decide
  have away (o n : Nat) (fits : o + n ≤ 104) :
      Foreign routine p sp (here + BitVec.ofNat 64 (7982304 + o)) n := by
    have := source.field o n fits
    rwa [at_, BitVec.add_assoc, ← BitVec.ofNat_add] at this
  have skip (c o v : Word) (n : Nat) (heap : Memory)
      (off : (c - 7982304#64).toNat + 8 ≤ 104) (fit : Within routine [(o, n)]) :
      readLE (storeLE n heap (sp + o) v) (here + c) 8 = readLE heap (here + c) 8 := by
    have := away (c - 7982304#64).toNat 8 off
    rw [BitVec.ofNat_add, BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm 7982304#64,
      BitVec.sub_add_cancel] at this
    exact (this.2.clear fit (sp + o, n) (by simp [spots])).read_store _ _
  x86_block code
  simp only [VectorFrame.zeroAdd, BitVec.reduceAdd]
  refine ⟨(away 96 8 (by decide)).1, (away 0 16 (by decide)).1, (away 16 16 (by decide)).1,
    (away 32 16 (by decide)).1, ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  simp (disch := decide) only [VectorFrame.zeroAdd, BitVec.reduceAdd, skip]
  refine ⟨(away 48 16 (by decide)).1, (away 64 16 (by decide)).1, (away 80 16 (by decide)).1, ?_⟩
  x86_store env code here coreAMD64SignatureHashSchnorr with [top]
  rw [top]
  refine ⟨env.push, by dsimp only; decide, _, .refl,
    ⟨rfl, rfl, ?_, rfl, rfl, by x86_kept kept with []⟩, rfl, rfl⟩
  have from_ (o : Word) : tagged + o = here + (7982304#64 + o) := by
    rw [at_, BitVec.add_assoc]
  simp only [seeded, from_, BitVec.reduceAdd]
  rfl

/-- The copy holds the bytes of the global context. -/
theorem seeded_copy (m : Memory) (sp x y : Word) :
    argument (seeded m sp x y) (sp + ctxAt) 104#64 = argument m tagged 104#64 := by
  refine Core.Sha.argument_blocks (n := 13) (by decide) fun k lt => ?_
  have at_ (o : Word) : sp + ctxAt + o = sp + (ctxAt + o) := BitVec.add_assoc ..
  unfold seeded
  rw [at_]
  interval_cases k <;>
    simp (disch := decide) only [Tokenizer.word, Nat.reduceMul, BitVec.ofNat_eq_ofNat,
      ctxAt, BitVec.reduceAdd, DisjointRead.read_field, Scan.read_eight]

/-- One byte is read as an argument. -/
theorem argument_one (m : Memory) (a : Word) : argument m a (BitVec.ofNat 64 1) =
    [UInt8.ofBitVec ((readLE m a 1).truncate 8)] := by
  simp [argument, readLE]

/-- The four slots. -/
theorem seeded_slots (m : Memory) (sp x y : Word) :
    readLE (seeded m sp x y) (sp + 8#64) 8 = sp + ctxAt ∧
      readLE (seeded m sp x y) (sp + 27#64) 1 = (y.truncate 8).zeroExtend 64 ∧
      readLE (seeded m sp x y) (sp + 28#64) 4 = resize false x ∧
      argument (seeded m sp x y) (sp + 52#64) (BitVec.ofNat 64 1) = [0] := by
  rw [argument_one]
  refine ⟨?_, ?_, ?_, ?_⟩
  · simp (disch := decide) only [seeded, DisjointRead.read_field, Scan.read_eight]
  · simp (disch := decide) only [seeded, DisjointRead.read_field, load1]
  · simp (disch := decide) only [seeded, DisjointRead.read_field, load4]
  · simp (disch := decide) only [seeded, DisjointRead.read_field, load1]
    rfl

/-- The copy changes only locals and the context. -/
theorem seeded_changes (m : Memory) (sp x y : Word) :
    Changes (spots sp [(8#64, 8), (24#64, 24), (52#64, 28), (ctxAt, 104)]) m (seeded m sp x y) := by
  have step {a b : Memory} {n : Nat} (o v : Word) (q : Word × Nat)
      (h : Changes (spots sp [(8#64, 8), (24#64, 24), (52#64, 28), (ctxAt, 104)]) a b)
      (fit : q ∈ [(8#64, 8), (24#64, 24), (52#64, 28), (ctxAt, 104)] ∧
        (o - q.1).toNat + n ≤ q.2) :
      Changes (spots sp [(8#64, 8), (24#64, 24), (52#64, 28), (ctxAt, 104)]) a
        (storeLE n b (sp + o) v) :=
    h.trans (StackBlock.spotStore fit.1 fit.2 b v)
  unfold seeded
  dsimp only
  iterate 12
    refine step _ _ (ctxAt, 104) ?_ (by decide)
  refine step _ _ (8#64, 8) ?_ (by decide)
  refine step _ _ (52#64, 28) ?_ (by decide)
  refine step _ _ (24#64, 24) ?_ (by decide)
  refine step _ _ (ctxAt, 104) ?_ (by decide)
  refine step _ _ (24#64, 24) ?_ (by decide)
  exact Changes.refl

/-- After the epoch byte the main context holds the prefix and a zero
byte. The slots hold the index, the version flag and the address of the
context. -/
theorem opened (env : Env routine p sp m) (h : Point routine sp fs m [] g 224#64 t)
    (source : Foreign routine p sp tagged 104) (data : Buffered m tagged bytes)
    (size : bytes.length ≤ k) (room : k + 1 < 2 ^ 64)
    (next : ∀ u l, readLE l (sp + 8#64) 8 = sp + ctxAt →
      readLE l (sp + 27#64) 1 = ((t.regs 11).truncate 8).zeroExtend 64 →
      readLE l (sp + 28#64) 4 = resize false (t.regs 1) →
      At sp fs m l g (bytes ++ [0]) (k + 1) 380#64 u → Served p (library p) post u) :
    Served p (library p) post t := by
  have same : t.mem = m := funext fun x => h.mem x (by simp [Outside])
  have run := seedSite h (same ▸ env) source
  rw [same] at run
  have change := spots_mono (seeded_changes m sp (t.regs 1) (t.regs 11)) (qs := working)
    (by simp [working, spilling, writing])
  obtain ⟨slot8, slot27, slot28, epoch⟩ := seeded_slots m sp (t.regs 1) (t.regs 11)
  refine Point.write (rs := spots sp working)
    ⟨h.pc, h.top, h.kept, h.tls, h.direction, same ▸ Changes.refl⟩ (main env) run (same ▸ change)
    (data.moved (seeded_copy m sp _ _)) epoch (env.load 52#64 1 (by decide))
    (DisjointRead.atOffsets sp (by decide)) (DisjointRead.atOffsets sp (by decide))
    (by simp only [List.length_singleton]; omega) (by decide) fun u hu changed => ?_
  refine next u _ slot8 slot27 slot28 ⟨hu, ?_, changed.mono (by simp [spent, spots, writing])⟩
  simp only [List.length_append, List.length_singleton]
  omega

end BtcLean.Impl.ISA.X86.SchnorrHash
