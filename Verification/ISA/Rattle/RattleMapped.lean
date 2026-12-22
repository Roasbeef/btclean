import RattleFetch

/-!
  # Fetching the finality instructions from memory

  The linked sweep supplies a boundary and instruction width. Rattle
  fetches the bytes at the live RIP, using the installed image throughout.

  Checked claims:
  * An instruction in a successful sweep decodes at that offset.
  * At every btcd and Core finality boundary, both machines consume
    the same mapped bytes and decode the same operation.
-/

open X86
namespace BtcLean.Impl.ISA.X86.Rattle

open BtcLean.Impl.Btcd.RiscV (Memory Word)
open BtcLean.Impl.Btcd.RiscV.Text (Mapped)
open BtcLean.Impl.ISA.FinalityImages
open BtcLean.Impl.ISA.RV64 (Permissions)
open _root_.X86.Decode (Dialect)

set_option maxRecDepth 16384

variable {code : Array Byte} {start fuel off n : Nat} {op : Instruction}
  {ops : List (Nat × Nat × Instruction)}

/-- Each triple in a successful sweep represents a checked instruction
at its recorded offset with exactly the recorded width. -/
theorem sweep_decodes (scan : sweep code start fuel = some ops)
    (mem : (off, off + n, op) ∈ ops) : decodeAt code off = some (op, n) := by
  induction fuel generalizing start ops with
  | zero =>
    have zero : sweep code start 0 = if start = code.size then some [] else none := by rfl
    rw [zero] at scan
    split at scan <;> simp_all
  | succ fuel ih =>
    rw [sweep_step] at scan
    by_cases h : start = code.size
    · rw [ite_eq_left h] at scan
      change some [] = some ops at scan
      rw [← Option.some.inj scan] at mem
      contradiction
    rw [ite_eq_right h] at scan
    cases dec : decodeAt code start with
    | none => rw [dec] at scan; contradiction
    | some pair =>
      obtain ⟨inst, width⟩ := pair
      rw [dec] at scan
      change (sweep code (start + width) fuel).bind
        (fun rest => some ((start, start + width, inst) :: rest)) = some ops at scan
      obtain ⟨rest, more, out⟩ := Option.bind_eq_some_iff.mp scan
      rw [← Option.some.inj out, List.mem_cons] at mem
      rcases mem with eq | tail
      · simp only [Prod.mk.injEq] at eq
        obtain ⟨rfl, eq, rfl⟩ := eq
        rwa [Nat.add_left_cancel eq]
      exact ih more tail

/-- Either of the two tested long-mode CPU configurations. -/
def Tested (d : Dialect) : Prop := d = intel ∨ d = amd

/-- For any interval accepted by the two decoder checks, an actual load
of the symbol supplies the bytes and operation to both machines. -/
theorem matched_slice {count : Nat} {base : Word} {m : Memory} {d : Dialect}
    (passed : agrees code count = true) (scan : sweep code 0 code.size = some ops)
    (mem : (off, off + n, op) ∈ ops) (mapped : Mapped base code m) (cpu : Tested d) :
    let pc := base + BitVec.ofNat 64 off
    firstDecode (parcels m pc) 15 = some (op, n) ∧
    ∃ i, decodeBytes d (parcels m pc n) = some i ∧ convert i = some op := by
  have dec := sweep_decodes scan mem
  refine ⟨fetch_of_decodeAt mapped dec, ?_⟩
  unfold agrees at passed
  rw [scan] at passed
  have all := (Bool.and_eq_true_iff.mp passed).2
  have pair := Bool.and_eq_true_iff.mp (List.all_eq_true.mp all _ mem)
  have good : matchesOp code d off (off + n) op = true := by
    rcases cpu with rfl | rfl
    · exact pair.1
    exact pair.2
  unfold matchesOp at good
  rw [Array.toList_extract, List.extract_eq_take_drop, Nat.add_sub_cancel_left] at good
  rw [parcels_eq_slice mapped (decodeAt_first dec).2.2.1]
  exact Option.bind_eq_some_iff.mp (eq_of_beq good)

/-- Every instruction of this mapped function fetches the same byte count
and operation in both machines for either tested decoder. -/
def FetchAgreement (image : Array Byte) : Prop :=
  ∀ {base : Word} {m : Memory} {p : RV64.Permissions} {r : Regs} {d : Dialect}
    {xs : List (Nat × Nat × Instruction)} {k width : Nat} {inst : Instruction},
    Mapped base image m → UserSpan p.executable base image.size →
    sweep image 0 image.size = some xs → (k, k + width, inst) ∈ xs →
    r.rip = base + BitVec.ofNat 64 k → Flat r → Tested d →
    firstDecode (parcels m r.rip) 15 = some (inst, width) ∧
    ∃ i, convert i = some inst ∧
      Fetches (Decode.fetch (fun _ _ => true) [] [] (_root_.X86.decode d) ⟨d.cpu, r⟩ r)
        r.rip [] (parcels m r.rip width)
        (.ret (some i, { r with rip := r.rip + BitVec.ofNat 64 width }))

/-- A checked function sweep yields fetch agreement at every boundary. -/
theorem fetch_agreement {count : Nat} (passed : agrees code count = true) :
    FetchAgreement code := by
  intro base m p r d xs k width inst mapped span scan mem pc flat cpu
  obtain ⟨first, i, ok, eq⟩ := matched_slice passed scan mem mapped cpu
  rw [← pc] at first ok
  have len : (parcels m r.rip width).length = width := by simp [parcels]
  have bytes : UserSpan p.executable r.rip (parcels m r.rip width).length := by
    rw [len, pc]
    exact span.field k width (decodeAt_first (sweep_decodes scan mem)).2.2.1
  have hit := fetch_exact ⟨d.cpu, r⟩ r flat d bytes ok
  rw [len] at hit
  exact ⟨first, i, eq, hit⟩

/-- Both decoders and the fetch protocol agree on all btcd finality intervals. -/
theorem btcd_fetch : FetchAgreement btcdAMD64 := fetch_agreement btcd_agree

/-- Both decoders and the fetch protocol agree on all Core finality intervals. -/
theorem core_fetch : FetchAgreement coreAMD64 := fetch_agreement core_agree

#assert_axioms sweep_decodes
#assert_axioms matched_slice
#assert_axioms btcd_fetch
#assert_axioms core_fetch

end BtcLean.Impl.ISA.X86.Rattle
