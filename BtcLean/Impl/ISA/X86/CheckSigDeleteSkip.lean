import BtcLean.Impl.ISA.Slices
import BtcLean.Impl.ISA.X86.CheckSigDeleteMatch
import BtcLean.Script.Interpreter.FindAndDelete

/-!
  # Skipping repeated patterns on x86-64

  The scan drops every copy of the pattern that starts at the iterator.
  The next opcode is read behind the last copy.

  Checked claims:
  * The iterator moves exactly as far as the reference deletion does.
  * The match count rises by the number of copies.
  * Only the iterator and one spill change.
-/

namespace BtcLean.Impl.ISA.X86.CheckSig

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE storeLE DisjointRead)
open BtcLean.Impl.ISA.EvalImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Script (dropRepeatedPrefix)
open StackBlock (spots)

variable {p : Permissions} {m : Memory} {r : Nat → Word} {f : Flags}
  {sp fs pattern pdata ptr : Word} {pcap found q : Nat} {pat code : List UInt8}

/-- The slots that change while copies are skipped. -/
def skipSpots : List (Word × Nat) := [(0, 8), (72, 8)]

/-- The compiled comparison decides the prefix test. -/
private theorem prefix_test (pats : ShaReply.argument m pdata (word pat.length) = pat)
    (codes : ShaReply.argument m ptr (word code.length) = code)
    (fit : q + pat.length ≤ code.length) :
    pat.isPrefixOf (code.drop q) = true ↔
      ∀ i < pat.length, m (pdata + word i) = m (ptr + word q + word i) := by
  rw [List.isPrefixOf_iff_prefix, List.prefix_iff_getElem?]
  have each (i : Nat) (lt : i < pat.length) :
      (code.drop q)[i]? = some pat[i] ↔ m (pdata + word i) = m (ptr + word q + word i) := by
    rw [slice_byte pats lt, BitVec.add_assoc, Counts.add, slice_byte codes (by omega),
      List.getElem?_drop, List.getElem?_eq_getElem (by omega), Option.some.injEq, eq_comm]
    exact ⟨congrArg _, UInt8.toBitVec_inj.mp⟩
  exact ⟨fun all i lt => (each i lt).mp (all i lt), fun all i lt => (each i lt).mpr (all i lt)⟩

/-- All copies at the iterator are skipped. -/
theorem deleteSkip (linked : Linked p m) (room : StackRoom p 4112 192 0 sp)
    (seek : DeleteSeek r sp pattern (ptr + word code.length) (ptr + word q) pdata pcap pat.length
      (code.length - q) found)
    (within : q ≤ code.length) (small : code.length < 2 ^ 31) (some : 0 < pat.length)
    (short : pat.length < 2 ^ 31) (few : found ≤ q)
    (iter : readLE m (sp + 72#64) 8 = ptr + word q)
    (access : UserSpan p.readable pattern 32) (field : pcap ≠ 0 → readLE m pattern 8 = pdata)
    (readp : UserSpan p.readable pdata pat.length) (readc : UserSpan p.readable ptr code.length)
    (gap : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 pattern 32)
    (gapp : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 pdata pat.length)
    (gapc : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 ptr code.length)
    (pats : ShaReply.argument m pdata (word pat.length) = pat)
    (codes : ShaReply.argument m ptr (word code.length) = code) :
    CheckedArrives p ⟨seekHead pcap, r, f, m, fs⟩ (fun t => ∃ j, t.pc = delete + 377 ∧
      t.fsBase = fs ∧ Changes (spots sp skipSpots) m t.mem ∧
      q + j * pat.length ≤ code.length ∧
      DeleteSeek t.regs sp pattern (ptr + word code.length) (ptr + word (q + j * pat.length))
        pdata pcap pat.length (code.length - (q + j * pat.length)) (found + j) ∧
      readLE t.mem (sp + 72#64) 8 = ptr + word (q + j * pat.length) ∧
      dropRepeatedPrefix pat (code.drop q) = code.drop (q + j * pat.length)) := by
  have user : (seekHead pcap).toNat < 2 ^ 47 := by
    unfold seekHead
    split <;> decide
  refine ⟨user, ?_⟩
  have apart {a : Word} {n : Nat}
      (gap : DisjointRead (sp - BitVec.ofNat 64 4112) 4304 a n) :
      Clear (spots sp skipSpots) a n := by
    intro s mem
    simp only [spots, skipSpots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    have at_ (o : Word) (fit : (o + BitVec.ofNat 64 4112).toNat + 8 ≤ 4304) :
        DisjointRead (sp + o) 8 a n := by
      have := gap.storeField (o + BitVec.ofNat 64 4112).toNat 8 fit
      rwa [show sp - BitVec.ofNat 64 4112 + BitVec.ofNat 64 (o + BitVec.ofNat 64 4112).toNat =
        sp + o by
          rw [BitVec.ofNat_toNat, BitVec.setWidth_eq, BitVec.add_comm o, ← BitVec.add_assoc,
            BitVec.sub_add_cancel]] at this
    rcases mem with rfl | rfl
    · exact at_ 0 (by decide)
    · exact at_ 72 (by decide)
  induction left : code.length - q using Nat.strongRecOn generalizing q r f m found with
  | _ rem ih =>
  subst left
  obtain ⟨-, t1, path1, tls1, seek1, ⟨less, pc1, mem1⟩ | ⟨fit, pc1, one, two, three, mem1⟩⟩ :=
    seekFirst (f := f) (fs := fs) linked room seek some (by omega) short access field
  · refine ⟨t1, path1, 0, pc1, tls1, mem1 ▸ .refl, by simpa using within, by simpa using seek1,
      by simpa [mem1] using iter, ?_⟩
    rw [dropRepeatedPrefix, dite_eq_right]
    · simp
    · rintro ⟨-, pre⟩
      have := (List.isPrefixOf_iff_prefix.mp pre).length_le
      rw [List.length_drop] at this
      omega
  have step1 : Changes (spots sp skipSpots) m t1.mem := by
    rw [mem1]
    spot_changes
  have ref1 : readLE t1.mem sp 8 = word pat.length := by rw [mem1, StackReads.eight]
  obtain ⟨pc, r1, f1, m1, fs1⟩ := t1
  dsimp only at *
  subst pc1 tls1
  have writes : ∀ s ∈ spots sp skipSpots, UserSpan p.writable s.1 s.2 := by
    intro s mem
    simp only [spots, skipSpots, List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil,
      or_false] at mem
    rcases mem with rfl | rfl
    · exact room.store 0 8 (by decide)
    · exact room.store 72 8 (by decide)
  have valuec := Counts.value (n := code.length) (by omega)
  have valuep := Counts.value (n := pat.length) (by omega)
  have pats1 := (step1.argument (valuep.symm ▸ apart gapp)).trans pats
  have codes1 := (step1.argument (valuec.symm ▸ apart gapc)).trans codes
  have linked1 := linked.changes step1 writes
  have readq : UserSpan p.readable (ptr + word q) pat.length := readc.field q _ (by omega)
  obtain ⟨-, t2, path2, tls2, mem2, seek2, ⟨all, pc2⟩ | ⟨bad, pc2⟩⟩ :=
    matchBytes (f := f1) (fs := fs1) linked1 seek1 some short one two three readp readq
  · obtain ⟨pc, r2, f2, m2, fs2⟩ := t2
    dsimp only at *
    subst pc2 tls2 mem2
    have next : ptr + word q + word pat.length = ptr + word (q + pat.length) := by
      rw [BitVec.add_assoc, Counts.add]
    obtain ⟨-, t3, path3, pc3, tls3, seek3, mem3⟩ := seekAdvance (f := f2) (fs := fs2)
      (rest := code.length - (q + pat.length)) linked1 room seek2 ref1 (by omega)
      (by rw [BitVec.add_assoc, Counts.add, Nat.add_sub_cancel' within]) (by omega) (by omega)
    rw [next] at seek3 mem3
    have step2 : Changes (spots sp skipSpots) m t3.mem := by
      refine step1.trans ?_
      rw [mem3]
      spot_changes
    obtain ⟨pc, r3, f3, m3, fs3⟩ := t3
    dsimp only at *
    subst pc3 tls3
    obtain ⟨t4, path4, j, pc4, tls4, keep4, fit4, seek4, iter4, drop4⟩ := ih _ (by omega)
      (f := f3) (q := q + pat.length) (linked.changes step2 writes) seek3 (by omega) (by omega)
      (by rw [mem3, StackReads.eight])
      (fun some => (step2.read fun s mem i lt => apart gap s mem i (by omega)).trans (field some))
      ((step2.argument (valuep.symm ▸ apart gapp)).trans pats)
      ((step2.argument (valuec.symm ▸ apart gapc)).trans codes) rfl
    have count : q + pat.length + j * pat.length = q + (j + 1) * pat.length := by
      rw [Nat.add_mul, Nat.one_mul]
      omega
    have total : found + 1 + j = found + (j + 1) := by omega
    rw [count] at fit4 seek4 iter4 drop4
    rw [total] at seek4
    refine ⟨t4, ((path1.trans path2).trans path3).trans path4, j + 1, pc4, tls4,
      step2.trans keep4, fit4, seek4, iter4, ?_⟩
    rw [dropRepeatedPrefix, dite_eq_left ⟨List.length_pos_iff.mp some,
      (prefix_test pats1 codes1 (by omega)).mpr all⟩, List.drop_drop]
    exact drop4
  · refine ⟨t2, path1.trans path2, 0, pc2, tls2, mem2 ▸ step1, by simpa using within,
      by simpa using seek2, ?_, ?_⟩
    · rw [mem2, mem1]
      have := StackReads.skipTop (m := m) (sp := sp) (v := word pat.length) (k := 8) (n := 8)
        72#64 (by decide)
      simpa using this.trans iter
    · rw [dropRepeatedPrefix, dite_eq_right]
      · simp
      · rintro ⟨-, pre⟩
        exact bad ((prefix_test pats1 codes1 (by omega)).mp pre)

end BtcLean.Impl.ISA.X86.CheckSig
