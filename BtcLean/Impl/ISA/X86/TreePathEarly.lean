import BtcLean.Impl.ISA.Spend.ScriptPathVerdict
import BtcLean.Impl.ISA.X86.TreePathChecked
import BtcLean.Impl.ISA.X86.TreePathPassed
import BtcLean.Impl.ISA.X86.TreeToolsSteady

/-!
  # Every Taproot script path up to the run of its script on btcd x86-64

  This module joins all steps of verifyWitnessProgram for a script path: the
  control block, the commitment, the leaf version, the scan for OP_SUCCESS
  opcodes and the check that the script parses.

  Checked claims:
  * If the rule of Script decides the spend before it runs the script, every run
    returns this verdict.
  * Otherwise every run reaches the preparation of the script, with the script
    and the engine in the frame.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTree

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (Wide lastRow lastRow_span)
open BtcLean.Impl.ISA.Scan (found)
open BtcLean.Impl.ISA.Spend (Parses earlyVerdict scan_malformed scan_parses)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Taproot (TreeTools)
open BtcLean.Impl.ISA.X86.WitnessKeyPath (KeyPassed Seat touched verify verifyArea InVerify)
open BtcLean.Script.Taproot (verifyScriptPath)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {sp g link vm wit cap o data len room : Word} {d less n k e fee most more : Nat}
  {m : Memory} {t : State}
  {post : State → Prop} {program control script : List UInt8}

/-- The heap that the function takes at most before the script runs. -/
def earlyCost (H : GoHeap) (fee more : Nat) (control : List UInt8) : Nat :=
  checkCost H fee control + more + more

/-- The function has returned the verdict to its caller. -/
def Ended (p : Permissions) (H : GoHeap) (I : Word → Prop) (sp g link vm o : Word) (cost : Nat)
    (ok : Prop) (m : Memory) (u : State) : Prop :=
  Runs link (sp + 392) g u ∧ GoEffect p writerAssert H sp (touched vm sp) cost m u.mem ∧
    KeyPassed p H I m vm o ok u

/-- The header of the witness program is a field of the engine. -/
theorem programSpan (read : Span p.readable vm 440) :
    Span (fun x => p.readable x ∧ Wide I vm x) (vm + 392) 24 := by
  have part := read.field 392 24 (by decide)
  refine ⟨part.1, fun i hi => ⟨part.2 i hi, .inr ?_⟩⟩
  change (vm + 392#64 + word i - vm).toNat < 424
  dsimp only [word]
  bv_omega

/-- Every run returns the verdict of the rule, or reaches the preparation of the
script. -/
theorem earlyRuns (h : WitnessKeyPath.Filled p H sp g d I vm o wit cap link data len room n k m t)
    (own : Seat p H ⟨sp, d, 424⟩ I vm m)
    (code : Linked p I m (verify, btcdAMD64VerifyWitnessProgram))
    (tools : TreeTools p lib H I m e fee most) (leaf : LeafTools p lib H less more I m)
    (many : 2 ≤ k ∧ k < 2 ^ 60) (canonical : link.toNat < 2 ^ 47)
    (deep : 8 ≤ e ∧ e + 552 ≤ d ∧ 360 + less ≤ d) (flags : readLE m vm 4 &&& 0x60000 = 0)
    (version : readLE m (vm + 80) 2 = 0)
    (rows : Span (fun x => p.readable x ∧ I x) wit (24 * k))
    (held : SliceAt (fun x => p.readable x ∧ Wide I vm x) m (vm + 392) program)
    (first_ : SliceAt (fun x => p.readable x ∧ Wide I vm x) m (lastRow wit k) control)
    (second : SliceAt (fun x => p.readable x ∧ Wide I vm x) m (lastRow wit (k - 1)) script)
    (limit : (readLE m (lastRow wit k + 16) 8).toNat < 2 ^ 63)
    (limit' : (readLE m (lastRow wit (k - 1) + 16) 8).toNat < 2 ^ 63)
    (size : script.length < 2 ^ 31) (wide : program.length = 32)
    (short : 64 ≤ most ∧ (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (left : H.charge 72 + earlyCost H fee more control ≤ H.room m)
    (ended : ∀ u ok, earlyVerdict program control script = some ok →
      Ended p H I sp g link vm o (H.charge 72 + earlyCost H fee more control) (ok = true) m u →
      Served p lib post u)
    (runs : ∀ u, earlyVerdict program control script = none →
      InVerify p H sp g d (Joined I vm o) t.mem t.mem (Runs (verify + 3438) sp g)
        (leafed (readLE m (lastRow wit (k - 1)) 8) (word script.length)
          (readLE m (lastRow wit (k - 1) + 16) 8) k (entered link vm wit cap))
        (earlyCost H fee more control) u → Served p lib post u) :
    Served p lib post t := by
  have fw := h.frame
  have toAll : ∀ x, Wide I vm x → Joined I vm o x := fun x mem =>
    .inl (mem.imp_right fun h => Nat.lt_trans h (by decide))
  have small : ∀ x, I x → Joined I vm o x := fun x mem => .inl (.inl mem)
  have same : ∀ x, I x → t.mem x = m x := fun x mem => h.same x (.inl mem)
  have move : ∀ x, I x → Joined I vm o x ∧ t.mem x = m x := fun x mem => ⟨small x mem, same x mem⟩
  have codeJ := code.steady move
  have leafJ := leaf.steady move
  have engine : Span (fun x => p.readable x ∧ Joined I vm o x) vm 440 := by
    have k := inner (I := I) (off := 0) (size := 440) own.read.1 (by decide)
    rw [show vm + word 0 = vm from BitVec.add_zero _] at k
    exact ⟨k.1, fun i hi => ⟨own.read.2 i hi, .inl (k.2 i hi)⟩⟩
  have low {n : Nat} (off : Nat) (fits : off + n ≤ 424) :
      readLE t.mem (vm + word off) n = readLE m (vm + word off) n := by
    refine ISA.Taproot.read_kept h.same ⟨by have := (own.read.field off n (by omega)).1; omega,
      fun i hi => .inr ?_⟩
    change (vm + word off + word i - vm).toNat < 424
    dsimp only [word]
    bv_omega
  have moved {a : Word} {bytes : List UInt8}
      (s : SliceAt (fun x => p.readable x ∧ Wide I vm x) m a bytes)
      (header : Span (fun x => p.readable x ∧ Wide I vm x) a 24) :
      SliceAt (fun x => p.readable x ∧ Joined I vm o x) t.mem a bytes := by
    have k := s.kept (fun x mem => h.same x mem.2) header
    exact ⟨k.size, k.room, k.span.mono fun x mem => ⟨mem.1, toAll x mem.2⟩, k.bytes⟩
  have row1 := lastRow_span rows (by omega : 0 < k)
  have row2 : Span (fun x => p.readable x ∧ I x) (lastRow wit (k - 1)) 24 :=
    rows.field (24 * (k - 1 - 1)) 24 (by omega)
  have rowRead {a : Word} (row : Span (fun x => p.readable x ∧ I x) a 24) (off : Nat)
      (fits : off + 8 ≤ 24) : readLE t.mem (a + word off) 8 = readLE m (a + word off) 8 :=
    ISA.Taproot.read_kept same ((row.mono fun _ h => h.2).field off 8 fits)
  have cap1 : readLE t.mem (lastRow wit k + 16) 8 = readLE m (lastRow wit k + 16) 8 :=
    rowRead row1 16 (by decide)
  have cap2 : readLE t.mem (lastRow wit (k - 1) + 16) 8 =
      readLE m (lastRow wit (k - 1) + 16) 8 := rowRead row2 16 (by decide)
  have ptr2 : readLE t.mem (lastRow wit (k - 1)) 8 = readLE m (lastRow wit (k - 1)) 8 := by
    generalize lastRow wit (k - 1) = a at row2
    have k := rowRead row2 0 (by decide)
    rwa [show a + word 0 = a from BitVec.add_zero a] at k
  have widen {a : Word} (row : Span (fun x => p.readable x ∧ I x) a 24) :
      Span (fun x => p.readable x ∧ Wide I vm x) a 24 := row.mono fun _ h => ⟨h.1, .inl h.2⟩
  have held' := moved held (programSpan own.read)
  have first' := moved first_ (widen row1)
  have second' := moved second (widen row2)
  have start : InVerify p H sp g d (Joined I vm o) t.mem t.mem (Runs (verify + 2757) sp g)
      (entered link vm wit cap) 0 t := by
    refine ⟨h.run, fw, .refl, ?_, ?_, h.cached⟩ <;> intro q mem <;>
      simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    · rcases mem with rfl | rfl | rfl | rfl
      exacts [h.slots.2, h.slots.1, h.table.1, h.table.2]
    rcases mem with rfl | rfl | rfl | rfl <;> dsimp only <;> omega
  have room := h.effect.grown.room
  unfold earlyCost at left ended runs
  refine commitRuns codeJ (tools.steady move) start h.args.2 many canonical ⟨deep.1, deep.2.1⟩
    engine (rows.mono fun x h => ⟨h.1, small x h.2⟩) held' first' second' (by rwa [cap1])
    wide short (by omega) (fun u no bad stop => ?_) fun u yes fine hu kind => ?_
  · refine ended u false (by rw [earlyVerdict, ite_eq_right no]) ⟨stop.1, ?_⟩
    exact passedOf h own (stop.2.weaken (by omega)) .refl (by simpa using bad)
      fun nil => absurd nil bad
  have contents : Stored (readLE t.mem (lastRow wit (k - 1)) 8) script t.mem := by
    intro i hi
    have eq := congrArg (·[i]?) second'.bytes
    have small : (word script.length).toNat = script.length := by
      rw [word, BitVec.toNat_ofNat]
      omega
    simp only [ShaReply.argument, List.getElem?_ofFn, small, hi, dite_true,
      List.getElem?_eq_getElem hi, Option.some.injEq] at eq
    exact congrArg UInt8.toBitVec eq
  have flags' : readLE t.mem vm 4 &&& 0x60000 = 0 := by
    have k := low (n := 4) 0 (by decide)
    rw [show vm + word 0 = vm from BitVec.add_zero _] at k
    rwa [k]
  have version' : readLE t.mem (vm + 80) 2 = 0 := (low (n := 2) 80 (by decide)).trans version
  have gap : DisjointRead o 72 sp 424 := by
    have k := (h.new.frame fw (off := 0) (l := 424) le_rfl).flip
    rwa [show sp + word 0 = sp from BitVec.add_zero _] at k
  rw [cap2, ptr2] at hu
  rw [ptr2] at contents
  have span := second'.span
  have fits := second'.room
  rw [ptr2] at span
  rw [cap2] at fits
  refine leafRuns codeJ leafJ hu fine kind (by omega) canonical span contents size fits.1 limit'
    engine flags' h.new.write ⟨gap, fun i hi => h.new.apart _ (code.2.1.2 i hi)⟩ h.held
    (by omega) (fun v win done => ?_) fun v tap miss hv => ?_
  · obtain ⟨run, nil, heap, rest, mem⟩ := done
    refine ended v true ?_ ⟨run, passedOf h own (rest.weaken (by omega)) ?_ (by simp [nil])
      fun _ => ?_⟩
    · rw [earlyVerdict, ite_eq_left yes]
      by_cases tap : control.headD 0 &&& 0xfe = 0xc0
      · have hit := win.resolve_left (not_not_intro tap)
        rw [Scan.found, decide_eq_true_eq] at hit
        rw [ite_eq_left tap, hit]
      · rw [ite_eq_right tap]
    · rw [mem]
      exact .store (off := 64) (List.mem_singleton_self _) (by decide) rfl _ _
    · rw [mem]
      simp [readLE, storeLE]
  refine checkedRuns codeJ leafJ hv (by omega) canonical span contents size fits.1 limit' engine
    version' (by omega) (fun w bad nonzero stop => ?_) fun w good hw => ?_
  · refine ended w false ?_ ⟨stop.1, passedOf h own stop.2 .refl (by simpa using nonzero)
      fun nil => absurd nil nonzero⟩
    rw [earlyVerdict, ite_eq_left yes, ite_eq_left tap, scan_malformed miss bad]
  · refine runs w ?_ hw
    rw [earlyVerdict, ite_eq_left yes, ite_eq_left tap, scan_parses miss good]

end BtcLean.Impl.ISA.X86.WitnessTree
