import BtcLean.Impl.ISA.RV64.WitnessHashFinish
import BtcLean.Impl.ISA.RV64.WitnessHashOperands
import BtcLean.Transaction.TxOut

/-!
  # The SINGLE output hash in RV64 SignatureHash

  For SINGLE with a matching output the routine hashes that output in a
  second context. It clears the context, runs the constructor and calls
  the output serializer. The double hash goes through a local buffer
  into the slot for the output hash.

  Checked claims:
  * The serializer appends the exact wire encoding of the output.
  * The slot receives the double SHA-256 of that encoding.
  * Only the second context, its buffer, the slot and the stack below
    the frame change.
-/

namespace BtcLean.Impl.ISA.RV64.Eval.WitnessHash

open BtcLean.Impl.Btcd.RiscV (Word Memory State readLE storeLE DisjointRead put put_apply)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open CoreSha (Service library saved)

set_option maxRecDepth 65536

open BtcLean.Serialize
open Core.Bip143 (outputBytes scriptLength scriptData)

variable {p : Permissions} {sp obj src : Word} {m : Memory} {rs : List (Word × Nat)}
  {g : Nat → Word} {t : State} {bytes : List UInt8} {post : State → Prop}

/-- Zero words stored at the listed offsets. -/
def wipe (m : Memory) (sp : Word) (os : List Word) : Memory :=
  os.foldl (fun heap o => storeLE 8 heap (sp + o) 0) m

/-- The zero words change only a range that encloses them. -/
theorem wipe_changes {z : Word × Nat} {os : List Word}
    (fits : StackBlock.Within z (os.map fun o => (o, 8))) (m : Memory) :
    Changes (spots sp [z]) m (wipe m sp os) := by
  induction os generalizing m with
  | nil => exact Changes.refl
  | cons o os ih =>
    exact (spotStore (r := z) (by simp) (fits (o, 8) (by simp)) m 0).trans
      (ih (fun q mem => fits q (by simp only [List.map_cons, List.mem_cons]; exact .inr mem)) _)

/-- The thirteen words of a hash context at an offset. -/
def context (c : Word) : List Word :=
  [c, c + 8, c + 16, c + 24, c + 32, c + 40, c + 48, c + 56, c + 64, c + 72, c + 80, c + 88, c + 96]

/-- Clearing the second context changes only that context. -/
theorem second_changes (m : Memory) (sp : Word) :
    Changes (spots sp [(400#64, 104)]) m (wipe m sp (context 400#64)) :=
  wipe_changes (by decide) m

/-- Clearing the digest buffer changes only that buffer. -/
theorem buffer_changes (m : Memory) (sp : Word) :
    Changes (spots sp [(368#64, 32)]) m (wipe m sp [368#64, 376#64, 384#64, 392#64]) :=
  wipe_changes (by decide) m

/-- The ranges changed while one output is hashed. -/
def pairing : List (Word × Nat) := [below, (240#64, 32), (368#64, 32), (400#64, 104)]

/-- The writer facts for the second context. -/
theorem Env.second {os : List (Word × Nat)} (env : Env p sp m) (fit : Within os)
    (lo : below ∈ os) (obj : (400#64, 104) ∈ os) : Writer p sp 400#64 m (spots sp os) := by
  refine ⟨env, ?_, List.mem_map.mpr ⟨_, lo, rfl⟩, List.mem_map.mpr ⟨_, obj, rfl⟩,
    by decide, by decide, DisjointRead.atOffsets sp (by decide)⟩
  intro r mem
  obtain ⟨q, inside, rfl⟩ := List.mem_map.mp mem
  exact env.store q.1 q.2 (fit q inside)

/-- The second context is cleared and passed to its constructor. -/
theorem pairSite (h : Point sp m rs g 1900#64 t) (env : Env p sp t.mem) :
    CheckedArrives p t (fun u => Call .construct sp (put g 18 (sp + 400#64))
      (wipe t.mem sp (context 400#64)) (sp + 400#64) 1936#64 u ∧ True) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  rv_window code ex
  rv_frame env code ex with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, rfl, by rv_writes kept with [put_apply]⟩, trivial⟩

/-- The address computed from the index is that of its output record. -/
private theorem scale (i : Nat) : (word i <<< 2 + word i) <<< 3 = word (40 * i) := by
  have : word (40 * i) = 40#64 * word i := BitVec.ofNat_mul ..
  rw [this]
  generalize word i = x
  bv_decide

/-- The serializer gets the amount and the script object of the output. -/
theorem rowSite {tx row : Word} {i : Nat} (h : Point sp m rs g 1936#64 t)
    (env : Env p sp t.mem) (ctx : g 18 = obj) (index : g 9 = word i) (body : g 21 = tx)
    (rows : readLE t.mem (tx + 24#64) 8 + word (40 * i) = row)
    (header : DataAccess p.readable (tx + 24#64) 8) (first : DataAccess p.readable row 8) :
    CheckedArrives p t (fun u => Call .output sp g t.mem obj 1960#64 u ∧
      u.regs 11 = readLE t.mem row 8 ∧ u.regs 12 = row + 8#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = obj := (kept 18 (by decide)).trans ctx
  have r9 : r 9 = word i := (kept 9 (by decide)).trans index
  have r21 : r 21 = tx := (kept 21 (by decide)).trans body
  replace rows : readLE mem (tx + 24) 8 + word (40 * i) = row := rows
  have next : readLE mem (tx + 24) 8 + (word (40 * i) + 8) = row + 8#64 := by
    rw [← BitVec.add_assoc, rows]
    rfl
  rv_window code ex
  simp only [r9, r18, r21, scale, rows, next]
  exact ⟨header, first, _, .refl,
    ⟨rfl, rfl, top, rfl, rfl, by rv_writes kept with [put_apply]⟩, rfl, rfl⟩

/-- The digest buffer is cleared and passed to Finalize. -/
theorem pairFinalize (h : Point sp m rs g 1960#64 t) (env : Env p sp t.mem) (ctx : g 18 = obj) :
    CheckedArrives p t (fun u => Call .finalize sp (put g 22 (sp + 368#64))
      (wipe t.mem sp [368#64, 376#64, 384#64, 392#64]) obj 1980#64 u ∧
        u.regs 11 = sp + 368#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = obj := (kept 18 (by decide)).trans ctx
  rv_window code ex
  rv_frame env code ex with [top]
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_writes kept with [put_apply]⟩, rfl⟩

/-- The second context is reset. -/
theorem pairReset (h : Point sp m rs g 1980#64 t) (env : Env p sp t.mem) (ctx : g 18 = obj) :
    CheckedArrives p t (fun u => Call .reset sp g t.mem obj 1986#64 u ∧ True) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r18 : r 18 = obj := (kept 18 (by decide)).trans ctx
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, r18, by rv_saved kept⟩, trivial⟩

/-- The first digest is written back into the second context. -/
theorem pairDigest (h : Point sp m rs g 1986#64 t) (env : Env p sp t.mem)
    (result : t.regs 10 = obj) (buf : g 22 = src) :
    CheckedArrives p t (fun u => Call .write sp g t.mem obj 1996#64 u ∧
      u.regs 11 = src ∧ u.regs 12 = 32#64) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r22 : r 22 = src := (kept 22 (by decide)).trans buf
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, result, by rv_saved kept⟩, r22, rfl⟩

/-- The second Finalize overwrites the digest buffer. -/
theorem pairLast (h : Point sp m rs g 1996#64 t) (env : Env p sp t.mem)
    (result : t.regs 10 = obj) (buf : g 22 = src) :
    CheckedArrives p t (fun u => Call .finalize sp g t.mem obj 2002#64 u ∧ u.regs 11 = src) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  have r22 : r 22 = src := (kept 22 (by decide)).trans buf
  rv_window code ex
  exact ⟨_, .refl, ⟨rfl, rfl, top, rfl, result, by rv_saved kept⟩, r22⟩

/-- A word of the digest buffer survives a store in the output slot. -/
private theorem buffer (heap : Memory) (sp o q v : Word)
    (gap : ∀ i : Fin 8, 8 ≤ (q + BitVec.ofNat 64 i.val - o).toNat) :
    readLE (storeLE 8 heap (sp + o) v) (sp + q) 8 = readLE heap (sp + q) 8 :=
  (DisjointRead.atOffsets sp gap).read_store _ _

/-- The digest is copied into the slot for the output hash. The path
joins the others where S6 is loaded. -/
theorem pairCopy (h : Point sp m rs g 2002#64 t) (env : Env p sp t.mem) :
    CheckedArrives p t (fun u => u.pc = here + 1372#64 ∧ u.regs 2 = sp ∧
      (∀ j ∈ saved, u.regs j = put g 23 (sp + 208#64) j) ∧
      u.mem = fetch t.mem (sp + 240#64) (sp + 368#64)) := by
  obtain ⟨pc, r, mem⟩ := t
  obtain ⟨rfl, top, kept, -⟩ := h
  replace top : r 2 = sp := top
  replace kept : ∀ j ∈ saved, r j = g j := kept
  have code : Mapped here coreRV64SignatureHash mem := env.text.1
  have ex := env.text.2
  rv_window code ex
  simp only [top]
  refine ⟨env.get (by decide), ?_⟩
  refine env.put code (by decide) ?_
  intro code
  rv_window code ex
  simp only [top]
  rw [buffer _ _ _ _ _ (by decide)]
  refine ⟨env.get (by decide), ?_⟩
  refine env.put code (by decide) ?_
  intro code
  rv_window code ex
  simp only [top]
  rw [buffer _ _ _ _ _ (by decide), buffer _ _ _ _ _ (by decide)]
  refine ⟨env.get (by decide), ?_⟩
  refine env.put code (by decide) ?_
  intro code
  rv_window code ex
  simp only [top]
  rw [buffer _ _ _ _ _ (by decide), buffer _ _ _ _ _ (by decide),
    buffer _ _ _ _ _ (by decide)]
  refine ⟨env.get (by decide), ?_⟩
  refine env.put code (by decide) ?_
  intro code
  rv_window code ex
  refine ⟨_, .refl, rfl, top, by rv_writes kept with [put_apply], ?_⟩
  simp only [fetch, put32, BitVec.add_assoc, BitVec.reduceAdd]
  rfl

end BtcLean.Impl.ISA.RV64.Eval.WitnessHash
