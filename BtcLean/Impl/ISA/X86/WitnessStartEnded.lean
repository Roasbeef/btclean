import BtcLean.Impl.ISA.LoopSaved
import BtcLean.Impl.ISA.LoopWitnessItems
import BtcLean.Impl.ISA.X86.PayToHashFirst
import BtcLean.Impl.ISA.X86.WitnessStartItems
import BtcLean.Impl.ISA.X86.WitnessStartRead

/-!
  # The end of verifyWitnessProgram on x86-64

  Checked claims:
  * `rows_copied`: a copy of all headers holds the same items.
  * `ended`: with the items on the main stack the function returns nil exactly if
    no item has more than 520 bytes.
  * `tested`: this holds from the call of GetStack on for a program of any
    version.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Loop (Rows lengths lengths_all)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Segwit (Avoid Fields)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode)
open BtcLean.Impl.ISA.X86.PayToHash (Calls Copied Engine Image get_run part_source source_front
  texts)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap} {c : Site}
  {sp g link vm main wit cap dst src : Word} {depth d fee count : Nat} {I : Word → Prop}
  {start m first : Memory} {s : State} {v : Setup} {rest : List Item}

/-- The copies of the headers hold the same items. -/
theorem rows_copied (h : Rows first src rest)
    (copies : ∀ x, x < rest.length → Copied m first dst src x) : Rows m dst rest :=
  h.copied fun k lt y mem => by
    obtain ⟨one, two, three⟩ := copies k lt
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact one.trans (congrArg (readLE first · 8) (BitVec.add_zero _).symm)
    · exact two
    · exact three

/-- From the call of GetStack the function reads the new stack back and tests the size of each
item. The engine has the known fields `E`, and the frame has the known words `l`. -/
theorem tested {l E : Fields} {t : State} (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (calls : Calls p lib H d fee)
    (error : ErrorCode p lib H d I start)
    (h : Kept p H layout sp g depth I start m l 0 m)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I m vm main E)
    (known : (288, 8, main) ∈ E ∧ (296, 8, word rest.length) ∈ E) (found : (384, 8, link) ∈ l)
    (away : Avoid l [(0, 8)] layout.top)
    (deep : 56 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (at_ : Enters btcdAMD64GetStackBase (here + word 2106) sp g m t) (t0 : t.regs 0 = vm + 288)
    (few : rest.length ≤ 1000) (rows : Rows m main rest)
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
  have low : vm + 288 + 8 = vm + 296 := BitVec.add_assoc _ _ _
  have k := h.entered at_ (by omega)
  have inside := e.enter h at_ inner tall
  have table : Source p H ⟨t.regs 4, 48 + d, 16⟩ t.mem main (24 * rest.length) :=
    source_front (.owned inside.table) (by omega)
  have left := (at_.hidden h.frame (by omega)).grown.room
  refine (get_run (main := main) (n := rest.length) (at_.enter h.frame get inner tall
    (by decide)) calls image le_rfl t0 ((inside.whole.1.field 288 1 (by decide))) (by omega)
    ⟨low ▸ inside.source 296 8 (by decide),
      low ▸ inside.holds _ known.2⟩
    ⟨inside.source 288 8 (by decide), inside.holds _ known.1⟩ table (by omega)).bind
    fun u ⟨back, ⟨u3, _⟩, new, _, copies, effect⟩ => ?_
  change Served p lib _ u
  have rows1 : Rows t.mem main rest := rows.copied fun k lt y mem => by
    have own : Source p H ⟨sp, depth, layout.top⟩ m (main + word (24 * k)) 24 :=
      part_source (.owned e.table) (24 * k) 24 (by omega)
    simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl
    · exact h.entered at_ (by omega) |>.load own 0 8 (by decide)
    · exact h.entered at_ (by omega) |>.load own 8 8 (by decide)
    · exact h.entered at_ (by omega) |>.load own 16 8 (by decide)
  have k2 := h.called at_ (by omega) effect away (by decide)
  rw [Nat.zero_add] at k2
  refine .block (items_start k2 code (at_.back back)) fun w ⟨run, ⟨w0, w1, w3⟩, mem⟩ => ?_
  rw [← mem] at k2 copies new
  have rows2 := rows_copied rows1 copies
  have k2 := k2.forget (l' := [(384, 8, link)]) (List.forall_mem_singleton.mpr found)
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

/-- After its call of GetStack the function tests the size of each item. -/
theorem sized (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (calls : Calls p lib H d fee)
    (error : ErrorCode p lib H d I start)
    (h : Kept p H layout sp g depth I start m [(384, 8, link)] 0 m)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I m vm main E)
    (fields : (288, 8, main) ∈ E ∧ (296, 8, word rest.length) ∈ E)
    (deep : 56 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (at_ : Enters btcdAMD64GetStackBase (here + word 2106) sp g m t) (t0 : t.regs 0 = vm + 288)
    (few : rest.length ≤ 1000) (rows : Rows m main rest)
    (small : ∀ x ∈ rest, x.bytes.length < 2 ^ 63)
    (rich : H.charge (24 * rest.length) + H.charge 24 ≤ H.room m) :
    Served p lib (fun t => Runs link (sp + word 392) g t ∧
      Kept p H layout sp g depth I start m [(384, 8, link)]
        (H.charge (24 * rest.length) + H.charge 24) t.mem ∧
      ((t.regs 0 = 0 ∧ ∀ x ∈ rest, x.bytes.length ≤ 520) ∨
        (t.regs 0 ≠ 0 ∧ ∃ x ∈ rest, 520 < x.bytes.length))) t :=
  tested image code calls error h e fields (.head _) (of_decide_eq_true rfl) deep canonical at_ t0
    few rows small rich

/-- The function reads the new stack back and tests the size of each item. -/
theorem ended (site : c = short ∨ c = long) (image : Image p I start)
    (code : Linked p I start (here, btcdAMD64VerifyWitnessProgram)) (calls : Calls p lib H d fee)
    (error : ErrorCode p lib H d I start)
    (h : Kept p H layout sp g depth I start s.mem (spilled vm wit cap link count) 0 s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (deep : 56 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (run : Runs (here + word c.filled) sp g s) (some' : v.data ≠ 0)
    (items : v.items = rest.length) (few : rest.length ≤ 1000) (rows : Rows s.mem main rest)
    (small : ∀ x ∈ rest, x.bytes.length < 2 ^ 63)
    (rich : H.charge (24 * rest.length) + H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => Runs link (sp + word 392) g t ∧
      Kept p H layout sp g depth I start s.mem [(384, 8, link)]
        (H.charge (24 * rest.length) + H.charge 24) t.mem ∧
      ((t.regs 0 = 0 ∧ ∀ x ∈ rest, x.bytes.length ≤ 520) ∨
        (t.regs 0 ≠ 0 ∧ ∃ x ∈ rest, 520 < x.bytes.length))) s := by
  have user := image.user
  have reads : Reads c := by
    rcases site with rfl | rfl
    · exact short_reads
    · exact long_reads
  refine .block (reads h e code user (by omega) run some') fun t ⟨at_, t0⟩ => ?_
  exact tested image code calls error h e ⟨by field_mem, by rw [← items]; field_mem⟩ (by simp)
    (of_decide_eq_true rfl) deep canonical at_ t0 few rows small rich

end BtcLean.Impl.ISA.X86.WitnessStart
