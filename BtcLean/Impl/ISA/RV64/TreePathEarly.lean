import BtcLean.Impl.ISA.RV64.TreePathChecked
import BtcLean.Impl.ISA.RV64.TreePathPassed
import BtcLean.Impl.ISA.Spend.ScriptPathVerdict

/-!
  # Every Taproot script path up to the run of its script on btcd RV64

  This module joins all steps of verifyWitnessProgram for a script path: the
  control block, the commitment, the leaf version, the scan for OP_SUCCESS
  opcodes and the check that the script parses.

  Checked claims:
  * If the rule of Script decides the spend before it runs the script, every run
    returns this verdict.
  * Otherwise every run reaches the preparation of the script, with the script
    and the engine in the frame.
-/

namespace BtcLean.Impl.ISA.RV64.WitnessTree

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.RV64.Execute (vectorFlag)
open BtcLean.Impl.ISA.RV64.ScriptHash (Inner inner)
open BtcLean.Impl.ISA.RV64.Taproot (ReadyIn TreeTools)
open BtcLean.Impl.ISA.RV64.WitnessKeyHash (verify verifyArea InVerify)
open BtcLean.Impl.ISA.RV64.WitnessKeyPath (KeyPassed Wide lastRow)
open BtcLean.Impl.ISA.Scan (found)
open BtcLean.Impl.ISA.Spend (Parses earlyVerdict scan_malformed scan_parses)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Script.Taproot (verifyScriptPath)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {I : Word → Prop}
  {S g link vm wit cap o : Word} {D k n e fee most more : Nat} {m : Memory} {t : State}
  {post : State → Prop} {program control script : List UInt8}

/-- The heap that the function takes at most before the script runs. -/
def earlyCost (H : GoHeap) (fee more : Nat) (control : List UInt8) : Nat :=
  checkCost H fee control + more + more

/-- The header of the witness program is a field of the engine. -/
theorem programSpan (read : Span p.readable vm 440) :
    Span (fun x => p.readable x ∧ Wide I vm x) (vm + 392) 24 := by
  have part := read.field 392 24 (by decide)
  refine ⟨part.1, fun i hi => ⟨part.2 i hi, .inr ?_⟩⟩
  change (vm + 392#64 + word i - vm).toNat < 424
  dsimp only [word]
  bv_omega

/-- The new object lies outside of the inputs and the engine. -/
private theorem wideApart {x : Word} (apart : ∀ x, I x → 72 ≤ (x - o).toNat)
    (place : DisjointRead o 72 vm 440) (mem : Wide I vm x) : 72 ≤ (x - o).toNat := by
  rcases mem with mem | inside
  · exact apart x mem
  have far := place (x - vm).toNat (Nat.lt_trans inside (by decide))
  rwa [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm, BitVec.sub_add_cancel] at far

/-- Every run returns the verdict of the rule, or reaches the preparation of the
script. -/
theorem earlyRuns (h : WitnessKeyPath.Filled p H S g D I vm o wit cap link k n m t)
    (f : GoFrame p H ⟨S, D, 40⟩ g I m m) (own : GoOwned p H ⟨S, D, 40⟩ I vm 440 m)
    (align : vm.toNat % 8 = 0)
    (code : Linked p (Wide I vm) m (verify, btcdRV64VerifyWitnessProgram))
    (tools : TreeTools p lib H (Joined I vm o) t.mem e fee most)
    (vector : Constant p (Wide I vm) m (vectorFlag, #[0]))
    (leaf : LeafCode p lib H g (Wide I vm) m more)
    (steady : SteadyCache p lib H) (many : 2 ≤ k ∧ k < 2 ^ 60) (even : link &&& ~~~1 = link)
    (deep : 8 ≤ e ∧ e + 904 ≤ D) (flags : readLE m vm 4 &&& 0x60000 = 0)
    (version : readLE m (vm + 80) 2 = 0)
    (rows : Span (fun x => p.readable x ∧ Wide I vm x) wit (24 * k))
    (rowsAligned : wit.toNat % 8 = 0)
    (held : SliceAt (fun x => p.readable x ∧ Wide I vm x) m (vm + 392) program)
    (first_ : SliceAt (fun x => p.readable x ∧ Wide I vm x) m (lastRow wit k) control)
    (second : SliceAt (fun x => p.readable x ∧ Wide I vm x) m (lastRow wit (k - 1)) script)
    (limit : (readLE m (lastRow wit k + 16) 8).toNat < 2 ^ 63)
    (limit' : (readLE m (lastRow wit (k - 1) + 16) 8).toNat < 2 ^ 63)
    (size : script.length < 2 ^ 31) (wide : program.length = 32)
    (short : 64 ≤ most ∧ (Script.Sighash.serializeScriptCode script).length + 1 ≤ most)
    (left : H.charge 72 + earlyCost H fee more control ≤ H.room m)
    (ended : ∀ u ok, earlyVerdict program control script = some ok →
      KeyPassed p H ⟨S, D, 40⟩ g I vm o link (H.charge 72 + earlyCost H fee more control)
        (ok = true) m u → Served p lib post u)
    (runs : ∀ u, earlyVerdict program control script = none →
      Rests p H (S - word 384) g (D - 384) (Joined I vm o) t.mem (earlyCost H fee more control)
        u.mem →
      InVerify p H (S - word 384) g (D - 384) (Joined I vm o) t.mem u.mem (verify + 2540)
        (leafed (readLE m (lastRow wit (k - 1)) 8) (word script.length)
          (readLE m (lastRow wit (k - 1) + 16) 8) k (entered link vm wit cap)) 0 u →
      Served p lib post u) :
    Served p lib post t := by
  have fw := h.frame
  have toAll : ∀ x, Wide I vm x → Joined I vm o x := fun x mem =>
    .inl (mem.imp_right fun h => Nat.lt_trans h (by decide))
  have same := h.same
  have codeJ := code.move toAll same
  have leafJ := leaf.carry toAll same
  have engine : Span (fun x => p.readable x ∧ Joined I vm o x) vm 440 := by
    have k := inner (I := I) (off := 0) (size := 440) own.read.1 (by decide)
    rw [show vm + word 0 = vm from BitVec.add_zero _] at k
    exact ⟨k.1, fun i hi => ⟨own.read.2 i hi, .inl (k.2 i hi)⟩⟩
  have low {n : Nat} (off : Nat) (fits : off + n ≤ 424) :
      readLE t.mem (vm + word off) n = readLE m (vm + word off) n := by
    refine Taproot.read_kept h.same ⟨by have := (own.read.field off n (by omega)).1; omega,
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
  have row1 := WitnessKeyPath.lastRow_span rows (by omega : 0 < k)
  have row2 : Span (fun x => p.readable x ∧ Wide I vm x) (lastRow wit (k - 1)) 24 :=
    rows.field (24 * (k - 1 - 1)) 24 (by omega)
  have rowRead {a : Word} (row : Span (fun x => p.readable x ∧ Wide I vm x) a 24) (off : Nat)
      (fits : off + 8 ≤ 24) : readLE t.mem (a + word off) 8 = readLE m (a + word off) 8 :=
    Taproot.read_kept same ((row.mono fun _ h => h.2).field off 8 fits)
  have cap1 : readLE t.mem (lastRow wit k + 16) 8 = readLE m (lastRow wit k + 16) 8 :=
    rowRead row1 16 (by decide)
  have cap2 : readLE t.mem (lastRow wit (k - 1) + 16) 8 =
      readLE m (lastRow wit (k - 1) + 16) 8 := rowRead row2 16 (by decide)
  have ptr2 : readLE t.mem (lastRow wit (k - 1)) 8 = readLE m (lastRow wit (k - 1)) 8 := by
    generalize lastRow wit (k - 1) = a at row2
    have k := rowRead row2 0 (by decide)
    rwa [show a + word 0 = a from BitVec.add_zero a] at k
  have held' := moved held (programSpan own.read)
  have first' := moved first_ row1
  have second' := moved second row2
  have start : InVerify p H (S - word 384) g (D - 384) (Joined I vm o) t.mem t.mem (verify + 2096)
      (entered link vm wit cap) 0 t := by
    refine ⟨h.pc, h.stack, h.thread, fw, .refl, ?_, by simp, h.cached⟩
    intro q mem
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · rw [show S - word 384 + word 0 = S - word 384 from BitVec.add_zero _]
      exact h.slots.2.1
    · exact h.slots.1
    · exact h.table.1
    exact h.table.2
  have room := h.grown.room
  have vectorJ : Constant p (Joined I vm o) t.mem (vectorFlag, #[0]) :=
    ⟨vector.1, vector.2.1.mono toAll, fun i hi => (same _ (vector.2.1.2 i hi)).trans
      (vector.2.2 i hi)⟩
  have deep' : (⟨S - word 384, D - 384, 424⟩ : StackArea).depth = D - 384 := rfl
  unfold earlyCost at left ended runs
  refine commitRuns codeJ tools vectorJ start h.args many even ⟨deep.1, by omega⟩ engine align
    (rows.mono fun x h => ⟨h.1, toAll x h.2⟩) rowsAligned held' first' second' (by rwa [cap1])
    wide short (by omega) (fun u no bad stop => ?_) fun u yes fine hu kind => ?_
  · refine ended u false (by rw [earlyVerdict, ite_eq_right no]) ?_
    exact passedOf h f own ((Rests.of fw stop.2.2.2).weaken (by omega)) .refl stop.1 stop.2.1
      stop.2.2.1 (by simpa using bad) fun nil => absurd nil bad
  have contents : ∀ i (hi : i < script.length),
      t.mem (readLE t.mem (lastRow wit (k - 1)) 8 + word i) = script[i].toBitVec := by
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
  have gap : DisjointRead o 72 (S - word 384) 424 := by
    have k := (h.new.frame fw (off := 0) (l := 424) le_rfl).flip
    rwa [show S - word 384 + word 0 = S - word 384 from BitVec.add_zero _] at k
  have object : Span (fun x => p.writable x ∧ Joined I vm o x) o 72 := by
    have k := inner (I := fun x => I x ∨ Inner vm 440 x) (off := 0) (size := 72) h.new.write.1
      (by decide)
    rw [show o + word 0 = o from BitVec.add_zero _] at k
    exact ⟨k.1, fun i hi => ⟨h.new.write.2 i hi, k.2 i hi⟩⟩
  rw [cap2, ptr2] at hu
  rw [ptr2] at contents
  have span := second'.span
  have fits := second'.room
  rw [ptr2] at span
  rw [cap2] at fits
  refine leafRuns codeJ leafJ steady hu fw fine kind (by omega) even span contents size fits.1
    limit' engine align flags' object h.place.1 ⟨gap, fun i hi =>
      wideApart (fun _ => h.new.apart _) h.place.2.2 (code.2.1.2 i hi)⟩ h.held
    (by omega) (fun v win done => ?_) fun v tap miss rest hv => ?_
  · obtain ⟨v1, v2, v27, v10, heap, rest, mem⟩ := done
    refine ended v true ?_ (passedOf h f own (rest.weaken (by omega)) ?_ v1 v2 v27 (by simp [v10])
      fun _ => ?_)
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
  refine checkedRuns codeJ leafJ steady hv rest (by omega) even span contents size fits.1 limit'
    engine align version' (by omega) (fun w bad w1 w2 w27 w10 rest => ?_) fun w good rest hw => ?_
  · refine ended w false ?_ (passedOf h f own rest .refl w1 w2 w27 (by simpa using w10)
      fun nil => absurd nil w10)
    rw [earlyVerdict, ite_eq_left yes, ite_eq_left tap, scan_malformed miss bad]
  · refine runs w ?_ rest hw
    rw [earlyVerdict, ite_eq_left yes, ite_eq_left tap, scan_parses miss good]

end BtcLean.Impl.ISA.RV64.WitnessTree
