import BtcLean.Impl.ISA.X86.WitnessStartDeep
import BtcLean.Impl.ISA.X86.WitnessStartEnded

/-!
  # The end of verifyWitnessProgram for any number of items on x86-64

  Checked claims:
  * `deep_fails`: if a tapscript starts with more than 1,000 items, then the function returns an
    error.
  * `deep_reads`, `deep_sized`: for a witness script the function tests the size of each item,
    however many there are and wherever the table of the stack is.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (Rows lengths lengths_all)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode Fills)
open BtcLean.Impl.ISA.X86.PayToHash (Calls Engine Filled Image get_run part_source span_front
  texts)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {sp g link vm main src table data : Word}
  {depth d fee count cost cap n : Nat} {I : Word → Prop} {start m first : Memory} {s t : State}
  {rest : List Item} {E l : Fields}

/-- The error value for a tapscript with too many items on its stack. -/
theorem deep_error : Fills here btcdAMD64VerifyWitnessProgram layout 1998 2057 352 := by
  start_fill

/-- Its return. -/
theorem deep_ends : Ends 2057 := by start_end

/-- After SetStack the function finds more than 1,000 items on the stack of a tapscript. -/
theorem deep_counts
    (h : Kept p H layout sp g depth I start first l cost s.mem) (self : (392, 8, vm) ∈ l)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main E)
    (known : (384, 8, 1) ∈ E ∧ (392, 8, data) ∈ E)
    (header : Filled p H vm main src n m table cap s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (run : Runs (here + word 3775) sp g s) (some' : data ≠ 0) (many : 1000 < n ∧ n < 2 ^ 29) :
    CheckedArrives p s fun u => Runs (here + word 1998) sp g u ∧ u.mem = s.mem := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have own : readLE s.mem (sp + 392) 8 = vm := h.holds _ self
  have one : readLE s.mem (vm + 384) 8 = 1 := e.holds _ known.1
  have two : readLE s.mem (vm + 392) 8 = data := e.holds _ known.2
  have three : readLE s.mem (vm + 296) 8 = word n := by
    have := header.header.2.1
    rwa [BitVec.add_assoc] at this
  refine from_pc run.pc ?_
  go_step text run []
  go_step text run [own, two, one]
  refine ⟨h.get user 392 8 (by decide), e.get user 392 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some')]
  go_step text run [one]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [three]
  refine ⟨e.get user 296 8 (by decide), ?_⟩
  have large :
      ¬(BitVec.truncate 32 (word n)).toInt ≤ (BitVec.truncate 32 (1000 : Word)).toInt := by
    rw [PayToHash.Get.half_int (by omega)]
    change ¬(n : Int) ≤ 1000
    omega
  rw [ite_eq_right fun le => large (of_decide_eq_true le)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, run.stack, run.thread, run.low, run.high⟩, rfl⟩

/-- Then it returns an error. -/
theorem deep_fails
    (h : Kept p H layout sp g depth I start first l cost s.mem)
    (self : (392, 8, vm) ∈ l ∧ (384, 8, link) ∈ l)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main E)
    (known : (384, 8, 1) ∈ E ∧ (392, 8, data) ∈ E)
    (header : Filled p H vm main src n m table cap s.mem)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (error : ErrorCode p lib H d I start) (deep : 8 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word 3775) sp g s) (some' : data ≠ 0) (many : 1000 < n ∧ n < 2 ^ 29)
    (rich : cost + H.charge 24 ≤ H.room first) :
    Served p lib (fun t => Runs link (sp + word 392) g t ∧ t.regs 0 ≠ 0 ∧
      Kept p H layout sp g depth I start first [(384, 8, link)] (cost + H.charge 24) t.mem) s := by
  refine .block (deep_counts h self.1 e known header code user run some' many)
    fun t ⟨run, same⟩ => ?_
  rw [← same] at h
  exact fails code error user deep_error deep_ends (by decide) canonical deep
    (h.forget (List.forall_mem_singleton.mpr self.2)) run rich
    fun t run bad k => .done ⟨run, bad, k⟩

/-- After SetStack the function asks for the items of the stack of a witness script. -/
theorem deep_reads
    (h : Kept p H layout sp g depth I start first l cost s.mem) (self : (392, 8, vm) ∈ l)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main E)
    (known : (384, 8, 0) ∈ E ∧ (392, 8, data) ∈ E)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs (here + word long.filled) sp g s) (some' : data ≠ 0) :
    CheckedArrives p s fun u =>
      Enters btcdAMD64GetStackBase (here + word 2106) sp g s.mem u ∧ u.regs 0 = vm + 288 := by
  have ex := code.1
  have text := code.now h.frame
  dsimp only at text ex
  have own : readLE s.mem (sp + 392) 8 = vm := h.holds _ self
  have one : readLE s.mem (vm + 384) 8 = 0 := e.holds _ known.1
  have two : readLE s.mem (vm + 392) 8 = data := e.holds _ known.2
  refine from_pc run.pc ?_
  go_step text run []
  go_step text run [own, two, one]
  refine ⟨h.get user 392 8 (by decide), e.get user 392 8 (by decide), ?_⟩
  rw [ite_eq_right (by simpa using some')]
  go_step text run [one]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_left (by decide)]
  go_step text run []
  rw [ite_eq_right (by simpa using some')]
  go_step text run [one]
  refine ⟨e.get user 384 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run []
  exact ⟨h.below user deep, by dsimp only; decide, _, .refl,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl⟩

/-- After its call of GetStack the function tests the size of each item. The table of the stack is
at `table`. -/
theorem deep_sized (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (calls : Calls p lib H d fee)
    (error : ErrorCode p lib H d I start)
    (h : Kept p H layout sp g depth I start m [(384, 8, link)] 0 m)
    (header : Source p H ⟨sp, depth, layout.top⟩ m (vm + 288) 24)
    (fields : readLE m (vm + 288) 8 = table ∧ readLE m (vm + 296) 8 = word rest.length)
    (own : Source p H ⟨sp, depth, layout.top⟩ m table (24 * rest.length))
    (deep : 56 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (at_ : Enters btcdAMD64GetStackBase (here + word 2106) sp g m t) (t0 : t.regs 0 = vm + 288)
    (few : rest.length < 2 ^ 29) (rows : Rows m table rest)
    (small : ∀ x ∈ rest, x.bytes.length < 2 ^ 63)
    (rich : H.charge (24 * rest.length) + H.charge 24 ≤ H.room m) :
    Served p lib (fun t => Runs link (sp + word 392) g t ∧
      Kept p H layout sp g depth I start m [(384, 8, link)]
        (H.charge (24 * rest.length) + H.charge 24) t.mem ∧
      ((t.regs 0 = 0 ∧ ∀ x ∈ rest, x.bytes.length ≤ 520) ∨
        (t.regs 0 ≠ 0 ∧ ∃ x ∈ rest, 520 < x.bytes.length))) t := by
  have user := image.user
  have get := image.code (PayToHash.Get.here, btcdAMD64GetStack) (by simp [texts])
  have inner : 8 + (48 + d) ≤ depth := by omega
  have tall : 16 ≤ 8 + layout.top := by decide
  have low : vm + 288 + word 0 = vm + 288 := BitVec.add_zero _
  have mid : vm + 288 + word 8 = vm + 296 := BitVec.add_assoc _ _ _
  have k := h.entered at_ (by omega)
  have one := part_source header 0 8 (by decide)
  have two := part_source header 8 8 (by decide)
  rw [low] at one
  rw [mid] at two
  have left := (at_.hidden h.frame (by omega)).grown.room
  refine (get_run (main := table) (n := rest.length) (at_.enter h.frame get inner tall
    (by decide)) calls image le_rfl t0 (span_front header.1 (by decide)) (by omega)
    ⟨mid ▸ h.passes at_ inner tall two, mid ▸ (k.word two).trans fields.2⟩
    ⟨h.passes at_ inner tall one, (k.word one).trans fields.1⟩ (h.passes at_ inner tall own)
    (by omega)).bind fun u ⟨back, ⟨u3, _⟩, new, _, copies, effect⟩ => ?_
  change Served p lib _ u
  have rows1 : Rows t.mem table rest := rows.copied fun j lt y mem => by
    have part := part_source own (24 * j) 24 (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact k.load part 0 8 (by decide)
    · exact k.load part 8 8 (by decide)
    · exact k.load part 16 8 (by decide)
  have k2 := h.called at_ (by omega) effect (of_decide_eq_true rfl) (by decide)
  rw [Nat.zero_add] at k2
  refine .block (items_start k2 code (at_.back back)) fun w ⟨run, ⟨w0, w1, w3⟩, mem⟩ => ?_
  rw [← mem] at k2 copies new
  have rows2 := rows_copied rows1 copies
  have span (x : Nat) (lt : x < rest.length) : UserSpan p.readable (u.regs 0 + word (24 * x) + 8) 8
      := by
    have := (user.read new.read).field (24 * x + 8) 8 (by omega)
    rwa [show u.regs 0 + BitVec.ofNat 64 (24 * x + 8) = u.regs 0 + word (24 * x) + 8 by
      rw [word, BitVec.ofNat_add, ← BitVec.add_assoc]; rfl] at this
  refine .block (items_run k2 code user canonical (by omega) (lengths rest)
    (fun x lt => ⟨span x lt, rows2.sizes x lt,
      (lengths_all (P := (· < 2 ^ 63))).mpr small x lt⟩) rest.length 0 w (Nat.zero_add _) run rfl
    (w0.trans (BitVec.add_zero _).symm) w1 (w3.trans u3)
    fun x lt => absurd lt (Nat.not_lt_zero x)) fun t2 ⟨same, out⟩ => ?_
  rw [← same] at k2
  rcases out with ⟨run, ⟨nil, _⟩, all⟩ | ⟨run, big⟩
  · exact .done ⟨run, k2.weaken (Nat.le_add_right _ _), .inl ⟨nil,
      (lengths_all (P := (· ≤ 520))).mp all⟩⟩
  refine fails code error user item_fills item_ends (by decide) canonical (by omega) k2 run rich
    fun t3 run bad k3 => .done ⟨run, k3, .inr ⟨bad, ?_⟩⟩
  by_contra! none
  obtain ⟨x, lt, over⟩ := big
  exact absurd ((lengths_all (P := (· ≤ 520))).mpr none x lt) (Nat.not_le.mpr over)

end BtcLean.Impl.ISA.X86.WitnessStart
