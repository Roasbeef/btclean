import BtcLean.Impl.ISA.X86.WitnessTurnJudge

/-!
  # Step calls verifyWitnessProgram on x86-64 at the end of a script

  Checked claims:
  * `asks`: if the script leaves a true item, then Step calls verifyWitnessProgram. The
    arguments are the engine and the witness of the input. Else the loop returns an
    error. The program can have any version. The script is the output script, or it is
    the redeem script of a P2SH input.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTurn

open BtcLean.Impl.Btcd.RiscV (Memory Word readLE)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.Spend (TxRead.count TxRead.entry)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop

set_option maxRecDepth 65536

variable {j : Job} {lib : Library} {w : Turn} {m heap : Memory} {link wit prog number : Word}
  {cost d i cap count room : Nat} {s u : State} {v : View} {o : Nat → Word}
  {items : List Item} {program : List UInt8} {mark : Word} {ex : List (Word × Nat)}

/-- Step is at the entry of verifyWitnessProgram. The engine has the words `v`. The memory
was `m` at the end of the script, and it was `heap` before the call. -/
structure Asked (j : Job) (w : Turn) (v : View) (ex : List (Word × Nat)) (wit : Word)
    (count room : Nat) (o : Nat → Word) (cost : Nat) (m heap : Memory) (t : State) : Prop where
  /-- The function. -/
  enters : Enters btcdAMD64VerifyWitnessProgramBase (step + word 1157) (w.a.sp - word 248) w.g
    heap t
  /-- The engine and the slice of the witness. -/
  args : t.regs 0 = j.pl.vm ∧ t.regs 3 = wit ∧ t.regs 1 = word count ∧ t.regs 7 = word room
  /-- The frames and the changes. -/
  between : Between j w (btcdAMD64ExecuteLoopBase + word 31) o ex cost m heap
  /-- The words of the engine. -/
  engine : PayToHash.Engine j.p j.H ⟨w.a.sp - word 248, w.a.depth - 248, turnLayout.top⟩ w.I heap
    j.pl.vm j.pl.main (v.fields j.pl.main)
  /-- The tokenizer and the list of scripts. -/
  known : v.list = j.pl.table ∧ v.count = j.pl.count ∧ v.index = j.pl.count ∧ v.ordinal = 0 ∧
    v.counted = 0 ∧ v.items ≤ 1000
  /-- The main stack. -/
  below : Below j w v heap

/-- From the return of CheckErrorCondition to the entry of verifyWitnessProgram. -/
theorem Passed.asks (h : Passed j w ex number prog i cap program.length s u)
    (N : EndNeeds j lib d) (big : 256 ≤ j.need)
    (V : InputSlice j.p j.pl.vm i wit count room w.I s.mem) :
    CheckedArrives j.p u fun t => ∃ v heap, (v.limit = cap ∧ v.data = prog ∧
        v.length = program.length ∧ v.number = number) ∧
      Asked j w v ex wit count room (outer s.mem (w.a.sp - word 248)) (2 * j.H.charge 24) s.mem
        heap t := by
  obtain ⟨run, r0, v, list, zeros, ⟨small, below⟩, ⟨data, length, rfl, wide, version⟩, E, M⟩ := h
  have h := M.ready
  have big : j.need + 256 ≤ w.a.depth := h.area.1
  have user := (N.clear _ _ h.extra).needs.slices.user
  obtain ⟨same, -⟩ := M.steady
  have T1 := V.steady fun x mem => ⟨mem, same x mem⟩
  have eight : j.pl.vm + 8 + 8 = j.pl.vm + 16 := by rw [BitVec.add_assoc]; rfl
  have base : readLE u.mem (j.pl.vm + 16) 8 = v.inputs := field% E 16 8 v.inputs
  have size : TxRead.count u.mem (j.pl.vm + 16) = v.size := by
    have h : readLE u.mem (j.pl.vm + 24) 8 = word v.size := field% E 24 8 (word v.size)
    rw [TxRead.count, show j.pl.vm + 16 + 8 = j.pl.vm + 24 by rw [BitVec.add_assoc]; rfl, h, word,
      BitVec.toNat_ofNat, Nat.mod_eq_of_lt wide]
  have lt := T1.index.2.2
  have ins := T1.tx.ins
  have record := T1.tx.input v.input (by rwa [eight])
  rw [eight] at ins record
  rw [size] at lt ins
  rw [base] at ins
  have few := ins.1
  refine arrives_mono (asks_start held_turn M.kept E (N.code _ _ h.extra).step user (by omega) run
    r0 ⟨lt, by omega⟩ ⟨(ins.field (8 * v.input) 8 (by omega)).mono fun _ s => s.1,
      by rw [TxRead.entry, base]⟩
    ⟨(record.field 64 24 (by decide)).mono fun _ s => s.1, T1.slice⟩)
    fun t ⟨at1, t0, t3, t1, t7⟩ => ?_
  exact ⟨v, u.mem, ⟨list.2.2, data, length, version⟩, at1, ⟨t0, t3, t1, t7⟩, M, E,
    ⟨list.1, list.2.1, zeros.1, zeros.2.1, zeros.2.2, small⟩, below⟩

/-- From the end of the script to the entry of verifyWitnessProgram. The program has
the version `number`. -/
theorem asks (N : EndNeeds j lib d)
    (C : ∀ I m, j.extra I m → FinalCheck.CheckCode j.p lib j.H d I m)
    (h : Ready (j.under 256) w s.mem) (free : Extra j w ex s.mem) (top : 64 ≤ w.a.top)
    (closed : w.st.conditions = []) (before : Precedes j.pl.index j.pl.count mark)
    (marked : readLE s.mem (j.pl.vm + 82) 1 = mark)
    (V : InputSlice j.p j.pl.vm i wit count room w.I s.mem) (some' : prog ≠ 0)
    (P : Names j.pl.vm prog program.length number cap s.mem)
    (canonical : link.toNat < 2 ^ 47) (deep : 232 + d ≤ j.need ∧ 296 ≤ j.need)
    (rich : 2 * j.H.charge 24 ≤ w.spare)
    (run : Runs (btcdAMD64EngineStepBase + word 412) (w.a.sp - word 248) w.g s)
    (self : s.regs 0 = j.pl.vm)
    (keeps : Loop.Keeps (btcdAMD64ExecuteLoopBase + word 31) j.pl.vm w.a.sp s.mem)
    (hold : Holding link j.pl.vm w.a.sp s.mem) :
    Served j.p lib (fun t =>
      (¬TopTrue false w.st.stack ∧ Over j w link ex False s.mem t) ∨
      (TopTrue false w.st.stack ∧ ∃ v heap, (v.limit = cap ∧ v.data = prog ∧
          v.length = program.length ∧ v.number = number) ∧
        Asked j w v ex wit count room (outer s.mem (w.a.sp - word 248)) (2 * j.H.charge 24)
          s.mem heap t)) s := by
  refine (judges N C h free top closed before marked V some' P canonical deep rich run self keeps
    hold).bind fun u out => ?_
  change Served j.p lib _ u
  rcases out with no | ⟨yes, passed⟩
  · exact .done (.inl no)
  · exact .block (passed.asks N (by omega) V) fun t there => .done (.inr ⟨yes, there⟩)

end BtcLean.Impl.ISA.X86.WitnessTurn
