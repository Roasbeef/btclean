import BtcLean.Impl.ISA.RV64.BuildWitnessEntry

/-!
  # The nested RV64 IsWitnessProgram return

  A failed witness test resumes the caller at offset 90.
  The nested function spills one word inside the helper frame.

  Checked claims:
  * The trace reaches IsWitnessProgram with the original slice
    and retires its return with false for every non-program.
  * Both return addresses and the witness-presence byte survive.
-/

namespace BtcLean.Impl.ISA.RV64.BuildWitness

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word errorType)
open BtcLean.Impl.ISA.Scan (Framed)

set_option maxRecDepth 32768

variable {p : Permissions} {r : Nat → Word} {m heap : Memory} {sp vm data ra : Word}
  {bytes : List UInt8}

variable {s : State}

/-- The caller and callee frames still contain both return words,
the engine and the witness-presence byte after the pointer spill. -/
theorem SavedWith.afterTest {present : Bool}
    (h : SavedWith present m heap sp vm ra) (data : Word) :
    SavedWith present m (storeLE 8 heap (sp + 8) data) sp vm ra := by
  refine ⟨Framed.write (by decide) h.1, ?_⟩
  have atBase (out : Memory) : readLE out sp 8 = readLE out (sp + 0) 8 := by simp
  rw [atBase]
  simp (disch := decide) only [DisjointRead.read_field]
  rw [← atBase]
  exact h.2

/-- The caller and callee frames still contain both return words,
the engine and the set witness byte after the pointer spill. -/
theorem Saved.afterTest (h : Saved m heap sp vm ra) (data : Word) :
    Saved m (storeLE 8 heap (sp + 8) data) sp vm ra :=
  SavedWith.afterTest (present := true) h data

/-- The complete nested call includes the mapped entry, a checked
trace to its return instruction and the checked return itself. -/
def ViaTest (p : Permissions) (m : Memory) (sp : Word) (r : Nat → Word) (s : State) : Prop :=
  ∃ start before, CheckedTrace p ⟨btcdRV64BuildWitnessProgramBase, r, m⟩ start ∧
    AtTest m sp r start ∧ CheckedTrace p start before ∧
    (∃ n, fetch before = some (.jalr 0 1 0, n)) ∧ CheckedStep p before s ∧
    s.pc = btcdRV64BuildWitnessProgramBase + 90 ∧ s.regs 2 = sp ∧
    s.regs 27 = r 27 ∧ s.regs 10 = 0 ∧ Saved m s.mem sp (r 10) (r 1)

/-- The two parts of the nested call form one checked trace. -/
theorem ViaTest.trace (via : ViaTest p m sp r s) :
    CheckedTrace p ⟨btcdRV64BuildWitnessProgramBase, r, m⟩ s := by
  obtain ⟨_, _, first, _, run, _, last, _⟩ := via
  exact first.trans (run.tail last)

/-- The checked call consumes the represented locking script and
returns false to buildWitnessProgram at offset 90 when the script
is outside the independent witness program template. -/
theorem test_none
    (mapped : Mapped btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram m)
    (ex : TextAccess p btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (safe : DisjointRead sp 153 btcdRV64BuildWitnessProgramBase btcdRV64BuildWitnessProgram.size)
    (test : Mapped btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram m)
    (run : TextAccess p btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram.size)
    (gap : DisjointRead sp 153 btcdRV64IsWitnessProgramBase btcdRV64IsWitnessProgram.size)
    (write : Span p.writable sp 153) (aligned : sp.toNat % 8 = 0)
    (stack : r 2 = sp + 88) (guard : DataAccess p.readable (r 27 + 16) 8)
    (room : (readLE m (r 27 + 16) 8).toNat < (r 2).toNat) (witness : r 17 = 1)
    (ptr : r 14 = data) (len : r 15 = word bytes.length) (bound : bytes.length < 2 ^ 64)
    (read : Span p.readable data bytes.length) (apart : DisjointRead sp 153 data bytes.length)
    (contents : ∀ i (hi : i < bytes.length), m (data + word i) = bytes[i].toBitVec)
    (absent : Script.witnessProgram? bytes = none) :
    ∃ s, ViaTest p m sp r s := by
  obtain ⟨⟨pc, rs, out⟩, path, call⟩ :=
    callTest mapped ex safe write aligned stack guard room witness
  have entry := call
  obtain ⟨dest, link, top, tg, addr, length, capacity, saved⟩ := call
  dsimp only at dest link top tg addr length capacity saved
  subst pc
  have image := saved.1.mapped gap test
  have valid := Spend.rvSlot (off := 8) (n := 8) write aligned (by decide) (by decide) (by decide)
  obtain ⟨before, after, body, ret, step, back, rsp, g, no, mem⟩ :=
    returns_none image run (gap.storeField 8 8 (by decide)) valid top
      (by rw [link]; decide +kernel) (addr.trans ptr) (length.trans len) bound read
      (apart.storeField 8 8 (by decide))
      (fun i hi => (saved.1.byte apart hi).trans (contents i hi)) absent
  refine ⟨after, _, before, path, entry, body, ret, step, back.trans link, rsp,
    g.trans tg, no, ?_⟩
  rw [mem]
  exact Saved.afterTest saved data

end BtcLean.Impl.ISA.RV64.BuildWitness
