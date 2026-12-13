import BtcLean.Impl.ISA.RV64.ExecutePositiveData

/-!
  # Completing Step after the first positive RV64 push

  Step discards the empty alternate stack error and advances the
  script index. The execution loop then calls the final condition
  check with the item and its payload still intact.

  Checked claims:
  * Step returns done and nil at the end of the second script.
  * The caller reaches the linked final check with the same byte.
-/

namespace BtcLean.Impl.ISA.RV64.Execute

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Scan (Framed)
open BtcLean.Impl.ISA.RV64.NewEngine
open BtcLean.Impl.ISA.Tokenizer (Storage Keeps word)
open BtcLean.Impl.ISA.Core.Heap (Preserved)

set_option maxRecDepth 32768

variable {p : Permissions} {live protect during : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old sp vm pair script cap main alt ra g : Word} {s t start : State}
  {respond : State → Option State} {buf : Word} {n : Nat} {op : UInt8} {out : Memory} {u : State}

/-- The final counter resets and script-index store preserve the
item, encoded byte and links and advance the script index to two. -/
theorem PositiveData.complete (data : PositiveData p live m old vm main ra buf n 1 t.mem)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (clear : Clear old vm 440) :
    PositiveData p live m old vm main ra buf n 2 (completedStep t.mem vm) := by
  have stores := completedStep_framed t.mem vm
  have keep (off : Word) (fits : off.toNat + 8 ≤ 296) :
      readLE (completedStep t.mem vm) (base old + off) 8 = readLE t.mem (base old + off) 8 :=
    stores _ _ (by simpa using (separate clear).1.flip.field off.toNat 8 fits)
  have sep := (itemEngine h).flip
  have kept (off : Word) (fits : off.toNat + 8 ≤ 24) :
      readLE (completedStep t.mem vm) (main + off) 8 = readLE t.mem (main + off) 8 :=
    stores _ _ (by simpa using sep.field off.toNat 8 fits)
  refine ⟨?_, data.plain.finished, finished_header data.header, ?_,
    (stores _ _ data.engine).trans data.byte, data.access, data.stack, data.engine,
    (returnedFrame h).engine.preserved data.kept stores⟩
  · simp (disch := decide) only [SavedCalls, keep]
    exact data.calls
  simp (disch := decide) only [SliceAt, kept]
  exact data.slice

/-- Step has returned done and nil and the same positive item is
ready for the final condition check. -/
def PositiveDone (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra g buf : Word) (n : Nat) (t : State) : Prop :=
  t.pc = btcdRV64ExecuteLoopBase + 40 ∧ t.regs 2 = base old + 256 ∧ t.regs 27 = g ∧
  t.regs 10 = 1 ∧ t.regs 11 = 0 ∧ t.regs 12 = 0 ∧
  PositiveData p live m old vm main ra buf n 2 t.mem

/-- From the DropN return, the checked Step continuation finishes
the locking script and returns done with a nil error. -/
theorem Dropped.positive
    (req : Dropped during heap (dropBase old) (r 27) t)
    (data : PositiveData p live m old vm main ra buf n 1 t.mem)
    (h : Success p live old vm pair m r script 0 cap main alt s)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [op]) (clear : Clear old vm 440) :
    Returns p t (PositiveDone p live m old vm main ra (r 27) buf n) := by
  have result := data.complete h clear
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, _⟩ := req
  dsimp only at addr top thread data result
  subst pc
  have image := images.method.after data.kept
  have engine := (returnedFrame h).engine
  have calls := data.calls
  have plain := data.plain
  have layout := ctx.access.layout
  obtain ⟨before, u, path, ret, last, dest, stack, tg, same, done, nil, zero⟩ :=
    resumeStep image.1 image.2.1 (engine.apart image.2.2.1)
      (region layout.read env.read) (aligned layout.read layout.aligned)
      engine.1.2.1 engine.2.1 engine.2.2.1 (separate clear).1
      (top.trans (drop_top old)) calls.2.2.1 plain.1 plain.2.1 plain.2.2.1 plain.2.2.2.1
      (by simpa using calls.1)
  exact ⟨before, u, path, ret, last, dest, stack, tg.trans thread, done, nil, zero,
    same.symm ▸ result⟩

/-- The final condition call receives the original engine and a
true finalScript flag. The loop's saved link and caller are intact. -/
def PositiveCondition (p : Permissions) (live : Word → Prop) (m : Memory)
    (old vm main ra g buf : Word) (n : Nat) (t : State) : Prop :=
  t.pc = btcdRV64CheckErrorConditionBase ∧ t.regs 1 = btcdRV64ExecuteLoopBase + 60 ∧
  t.regs 2 = base old + 256 ∧ t.regs 27 = g ∧ t.regs 10 = vm ∧ t.regs 11 = 1 ∧
  PositiveData p live m old vm main ra buf n 2 t.mem

/-- The linked loop discards the done flag after testing it, reloads
its receiver and invokes the final condition check. -/
theorem PositiveDone.check (h : PositiveDone p live m old vm main ra g buf n t)
    (env : Setup p live old m) (images : Images p live old m)
    (ctx : Parsing p live m old (r 27) (r 10) [op]) :
    CheckedArrives p t (PositiveCondition p live m old vm main ra g buf n) := by
  obtain ⟨pc, rs, out⟩ := t
  obtain ⟨addr, top, thread, done, nil, _, data⟩ := h
  dsimp only at addr top thread done nil data
  subst pc
  have image := images.loop.after data.kept
  have mapped := image.1
  have ex := image.2.1
  have layout := ctx.access.layout
  have read := region layout.read env.read
  have align := aligned layout.read layout.aligned
  have saved := data.calls.2.2.2.2
  rv_block mapped
  rw [nil, ite_eq_right (by decide)]
  rv_block mapped
  rw [done, ite_eq_right (by decide)]
  rv_block mapped
  rw [top, BitVec.add_assoc, show (256 : Word) + 32 = 288 from rfl, saved]
  refine ⟨Spend.rvSlot read align (by decide) (by decide) (by decide), ?_⟩
  exact ⟨_, .refl, rfl, rfl, top, thread, rfl, rfl, data⟩

end BtcLean.Impl.ISA.RV64.Execute
