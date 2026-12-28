import BtcLean.Impl.ISA.X86.GoPrologue
import BtcLean.Impl.ISA.X86.WireBench
import BtcLean.Impl.ISA.X86.WireNeeds
import BtcLean.Impl.ISA.X86.WireNumber

/-!
  # WriteVarIntBuf on x86-64

  btcd writes every count as a CompactSize integer. It stores the marker and
  the bytes of the count in a shared buffer and passes them to the writer.

  Checked claims:
  * Every run appends the encoding of the count and returns a nil error. For a
    count of 2^32 or more it writes the marker and the count separately.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Wire (Port)

set_option maxRecDepth 32768

namespace Compact

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64WriteVarIntBufBase

/-- The frame of the routine and its seven argument slots. -/
abbrev layout : Layout := ⟨40, 56⟩

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {sp g b link : Word}
  {depth d n cost : Nat} {I : Word → Prop} {start first : Memory} {msg : List UInt8} {s : State}

/-- The state at a call of the Write method with the encoded count, and the return
offset of the call. -/
def Asked (p : Permissions) (H : GoHeap) (w : Port) (sp g : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (link b : Word) (cost n : Nat) (msg : List UInt8) (ret : Word)
    (u : State) : Prop :=
  ∃ m, Bench p H layout w sp g depth I start first [(40, 8, link)] cost msg m ∧
    Enters w.kind.entry (here + ret) sp g m u ∧ u.regs 0 = w.sink ∧ u.regs 3 = b ∧
    u.regs 1 = word (CompactSize.encode (UInt64.ofNat n)).length ∧ u.regs 7 = 8 ∧
    Stored b (CompactSize.encode (UInt64.ofNat n)) m

/-- The arguments of the routine. -/
structure Args (w : Port) (b : Word) (n : Nat) (s : State) : Prop where
  /-- The method table. -/
  tab : s.regs 0 = w.tab
  /-- The object behind the writer. -/
  sink : s.regs 3 = w.sink
  /-- The count. -/
  count : s.regs 7 = word n
  /-- The buffer. -/
  buffer : s.regs 6 = b
  /-- Its length. -/
  len : s.regs 8 = 8
  /-- Its capacity. -/
  cap : s.regs 9 = 8

/-- A count below 253 is one byte. -/
theorem short (h : Bench p H layout w sp g depth I start first [(40, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarIntBuf)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 40) g s) (own : (b, 8) ∈ w.owns)
    (args : Args w b n s) (small : n < 253) :
    CheckedArrives p s (Asked p H w sp g depth I start first link b cost n msg 74) := by
  obtain ⟨r0, r3, r7, r6, r8, r9⟩ := args
  have value : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 40 32 [(40, 8, link)]
  simp only [r0]
  go_put user code k text 48 8 (w.tab) rfl
  go_step text run [r3]
  go_put user code k text 56 8 (w.sink) rfl
  go_step text run [r6]
  go_put user code k text 80 8 b rfl
  go_step text run [r7]
  rw [ite_eq_right (by simpa [value] using small)]
  go_step text run [r8]
  rw [ite_eq_right (by decide)]
  go_step text run [r6, r7]
  go_forget k [(40, 8, link)]
  have bytes := count_short small
  have size := CompactSize.encodeFixedWidth_length 1 (UInt64.ofNat n)
  refine h.fill user k code own stored_nil (CompactSize.encodeFixedWidth 1 (UInt64.ofNat n)) size
    (add_zero_word b).symm (number_fixed (by decide)) (by decide) (by decide)
    fun q h k text stored => ?_
  rw [List.nil_append, ← bytes] at stored
  go_step text run [r0, r3, r6, r9, (h.method user serves).2]
  exact ⟨(h.method user serves).1, k.below user deep, w.kind.entry_low, _, .refl, _, h,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, by rw [bytes, size]; rfl, rfl,
    stored⟩

/-- A larger count needs a marker. -/
theorem long (h : Bench p H layout w sp g depth I start first [(40, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarIntBuf)) (user : Canonical p)
    (run : Runs here (sp + word 40) g s) (args : Args w b n s) (lo : 253 ≤ n) (hi : n < 2 ^ 64) :
    CheckedArrives p s fun u => Runs (here + 86) sp g u ∧ Args w b n u ∧
      Bench p H layout w sp g depth I start first [(40, 8, link)] cost msg u.mem := by
  obtain ⟨r0, r3, r7, r6, r8, r9⟩ := args
  have value : (word n).toNat = n := Nat.mod_eq_of_lt (by omega)
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 40 32 [(40, 8, link)]
  simp only [r0]
  go_put user code k text 48 8 (w.tab) rfl
  go_step text run [r3]
  go_put user code k text 56 8 (w.sink) rfl
  go_step text run [r6]
  go_put user code k text 80 8 b rfl
  go_step text run [r7]
  rw [ite_eq_left (by simpa [value] using lo)]
  go_forget k [(40, 8, link)]
  exact ⟨by dsimp only; decide, _, .refl, ⟨rfl, rfl, run.thread, run.low, run.high⟩,
    ⟨r0, r3, r7, r6, r8, r9⟩, h.turn k⟩

/-- A count below 2^16 has a marker and two bytes. -/
theorem medium (h : Bench p H layout w sp g depth I start first [(40, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarIntBuf)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs (here + 86) sp g s) (own : (b, 8) ∈ w.owns)
    (args : Args w b n s) (lo : 253 ≤ n) (hi : n < 2 ^ 16) :
    CheckedArrives p s (Asked p H w sp g depth I start first link b cost n msg 142) := by
  obtain ⟨r0, r3, r7, r6, r8, r9⟩ := args
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r7]
  rw [ite_eq_right (show ¬(!(decide ((word n).toNat < BitVec.toNat 65535) || word n == 65535)) =
    true from not_above_words (b := 65535) (by omega) (by decide))]
  go_step text run [r8]
  rw [ite_eq_right (by decide)]
  go_step text run [r6]
  have bytes := count_medium lo hi
  have size := CompactSize.encodeFixedWidth_length 2 (UInt64.ofNat n)
  refine h.fill user k code own stored_nil [0xfd] rfl (add_zero_word b).symm
    (marker_byte (by decide)) (by decide) (by decide) fun q h k text stored => ?_
  go_step text run [r9]
  rw [ite_eq_right (by decide)]
  go_step text run [r6, r7]
  refine h.fill user k code own stored (CompactSize.encodeFixedWidth 2 (UInt64.ofNat n)) size
    rfl (number_fixed (by decide)) (by decide) (by decide) fun q h k text stored => ?_
  rw [List.nil_append, ← bytes] at stored
  go_step text run [r0, r3, r6, r9, (h.method user serves).2]
  exact ⟨(h.method user serves).1, k.below user deep, w.kind.entry_low, _, .refl, _, h,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, by
      rw [bytes, List.length_append, size]; rfl, rfl, stored⟩

/-- A count below 2^32 has a marker and four bytes. -/
theorem wide (h : Bench p H layout w sp g depth I start first [(40, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarIntBuf)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs (here + 86) sp g s) (own : (b, 8) ∈ w.owns)
    (args : Args w b n s) (lo : 2 ^ 16 ≤ n) (hi : n < 2 ^ 32) :
    CheckedArrives p s (Asked p H w sp g depth I start first link b cost n msg 210) := by
  obtain ⟨r0, r3, r7, r6, r8, r9⟩ := args
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r7]
  rw [ite_eq_left (show (!(decide ((word n).toNat < BitVec.toNat 65535) || word n == 65535)) =
    true from over_words (b := 65535) (by omega) (by omega))]
  go_step text run [r7]
  rw [ite_eq_right (show ¬(!(decide ((word n).toNat <
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (4294967295 : Word))).toNat) ||
      word n == BitVec.zeroExtend 64 (BitVec.truncate 32 (4294967295 : Word)))) = true from
        not_above_words (b := 4294967295) (by omega) (by decide))]
  go_step text run [r8]
  rw [ite_eq_right (by decide)]
  go_step text run [r6]
  have bytes := count_wide lo hi
  have size := CompactSize.encodeFixedWidth_length 4 (UInt64.ofNat n)
  refine h.fill user k code own stored_nil [0xfe] rfl (add_zero_word b).symm
    (marker_byte (by decide)) (by decide) (by decide) fun q h k text stored => ?_
  go_step text run [r9]
  rw [ite_eq_right (by decide)]
  go_step text run [r6, r7]
  refine h.fill user k code own stored (CompactSize.encodeFixedWidth 4 (UInt64.ofNat n)) size
    rfl (number_fixed (by decide)) (by decide) (by decide) fun q h k text stored => ?_
  rw [List.nil_append, ← bytes] at stored
  go_step text run [r0, r3, r6, r9, (h.method user serves).2]
  exact ⟨(h.method user serves).1, k.below user deep, w.kind.entry_low, _, .refl, _, h,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, by
      rw [bytes, List.length_append, size]; rfl, rfl, stored⟩

/-- The words that the routine saves while it writes the marker of a count of
2^32 or more. -/
abbrev saved (w : Port) (b link : Word) (n : Nat) : Fields :=
  [(96, 8, 8), (48, 8, w.tab), (56, 8, w.sink), (80, 8, b), (88, 8, 8), (72, 8, word n),
    (40, 8, link)]

/-- For a count of 2^32 or more the routine first writes the marker alone. -/
theorem huge (h : Bench p H layout w sp g depth I start first [(40, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarIntBuf)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs (here + 86) sp g s) (own : (b, 8) ∈ w.owns)
    (args : Args w b n s) (lo : 2 ^ 32 ≤ n) (hi : n < 2 ^ 63) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first (saved w b link n) cost msg m ∧
      Enters w.kind.entry (here + 286) sp g m u ∧ u.regs 0 = w.sink ∧
      u.regs 3 = b ∧ u.regs 1 = 1 ∧ u.regs 7 = 8 ∧ Stored b [0xff] m := by
  obtain ⟨r0, r3, r7, r6, r8, r9⟩ := args
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [r7]
  rw [ite_eq_left (show (!(decide ((word n).toNat < BitVec.toNat 65535) || word n == 65535)) =
    true from over_words (b := 65535) (by omega) (by omega))]
  go_step text run [r7]
  rw [ite_eq_left (show (!(decide ((word n).toNat <
    (BitVec.zeroExtend 64 (BitVec.truncate 32 (4294967295 : Word))).toNat) ||
      word n == BitVec.zeroExtend 64 (BitVec.truncate 32 (4294967295 : Word)))) = true from
        over_words (b := 4294967295) (by omega) (by omega))]
  go_step text run [r8]
  rw [ite_eq_right (by decide)]
  go_step text run [r7]
  go_put user code k text 72 8 (word n) rfl
  go_step text run [r8]
  go_put user code k text 88 8 8 rfl
  go_step text run [r6]
  go_put user code k text 80 8 b rfl
  go_step text run [r3]
  go_put user code k text 56 8 (w.sink) rfl
  go_step text run [r0]
  go_put user code k text 48 8 (w.tab) rfl
  go_step text run [r9]
  go_put user code k text 96 8 8 rfl
  go_step text run [r6]
  refine h.fill user k code own stored_nil [0xff] rfl (add_zero_word b).symm
    (marker_byte (by decide)) (by decide) (by decide) fun q h k text stored => ?_
  go_step text run [r0, r3, r6, r9, (h.method user serves).2]
  exact ⟨(h.method user serves).1, k.below user deep, w.kind.entry_low, _, .refl, _, h,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, stored⟩

/-- The routine writes the eight bytes of the count. -/
theorem rest
    (h : Bench p H layout w sp g depth I start first (saved w b link n) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarIntBuf)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs (here + 286) sp g s) (own : (b, 8) ∈ w.owns)
    (ok : s.regs 3 = 0) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first (saved w b link n) cost msg m ∧
      Enters w.kind.entry (here + 339) sp g m u ∧ u.regs 0 = w.sink ∧
      u.regs 3 = b ∧ u.regs 1 = 8 ∧ u.regs 7 = 8 ∧
      Stored b (CompactSize.encodeFixedWidth 8 (UInt64.ofNat n)) m := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 88 8 8]
  refine ⟨k.get user 88 8 (by decide), ?_⟩
  rw [ite_eq_right (by decide)]
  go_step text run [known% k 72 8 (word n), known% k 80 8 b]
  refine ⟨k.get user 72 8 (by decide), k.get user 80 8 (by decide), ?_⟩
  have size := CompactSize.encodeFixedWidth_length 8 (UInt64.ofNat n)
  refine h.fill user k code own stored_nil (CompactSize.encodeFixedWidth 8 (UInt64.ofNat n)) size
    (add_zero_word b).symm (number_fixed (by decide)) (by decide) (by decide)
    fun q h k text stored => ?_
  go_step text run [known% k 48 8 (w.tab), known% k 56 8 (w.sink), known% k 96 8 8,
    (h.method user serves).2]
  exact ⟨k.get user 48 8 (by decide), (h.method user serves).1, k.get user 56 8 (by decide),
    k.get user 96 8 (by decide), k.below user deep, w.kind.entry_low, _, .refl, _, h,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl, stored⟩

/-- The routine returns what the Write method answered. -/
theorem leave {ret : Word} {l : Fields} (mem : (40, 8, link) ∈ l)
    (h : Bench p H layout w sp g depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarIntBuf)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (place : ret = 74 ∨ ret = 142 ∨ ret = 210 ∨ ret = 339)
    (run : Runs (here + ret) sp g s) (r3 : s.regs 3 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 48) g u ∧ u.regs 0 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 40#64) 8 = link := k.holds _ mem
  refine from_pc run.pc ?_
  rcases place with rfl | rfl | rfl | rfl <;> go_step text run [link', r3] <;>
  exact ⟨k.get user 32 8 (by decide), k.get user 40 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial⟩

end Compact

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {b : Word} {depth d n : Nat}
  {I : Word → Prop} {start : Memory} {msg : List UInt8} {s : State}

/-- Every run of the routine appends the CompactSize encoding of the count. -/
theorem compact_run
    (enter : GoEnter p H depth 64 Compact.here btcdAMD64WriteVarIntBuf I start s)
    (codes : Codes p I start)
    (serves : w.Serves p lib H d I start) (deep : 48 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 64⟩ I w msg s.mem) (own : (b, 8) ∈ w.owns)
    (args : Compact.Args w b n s) (small : n < 2 ^ 63)
    (short : w.kind.Fits (msg ++ CompactSize.encode (UInt64.ofNat n)).length)
    (cash : 2 * w.kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H w 56 (2 * w.kind.fee)
      (msg ++ CompactSize.encode (UInt64.ofNat n)) s) s := by
  have user := codes.1
  have code := codes.2 (btcdAMD64WriteVarIntBufBase, btcdAMD64WriteVarIntBuf)
    (by simp [bodies, texts])
  have some' : 8 ≤ 8 + d := by omega
  obtain ⟨sp, run, bench, close⟩ := Bench.seat (L := Compact.layout) (d := 8 + d) enter desk
    (show 40 + (8 + d) ≤ depth by omega) (by decide)
  rcases Nat.lt_or_ge n (2 ^ 32) with small | lo
  · have bytes := count_length small
    have asked : Served p lib (fun u => ∃ ret, (ret = 74 ∨ ret = 142 ∨ ret = 210 ∨ ret = 339) ∧
        Compact.Asked p H w sp (s.regs 14) (8 + d) I start s.mem
          (readLE s.mem (s.regs 4) 8) b 0 n msg ret u) s := by
      rcases Nat.lt_or_ge n 253 with low | lo
      · exact Served.block (Compact.short bench code user serves some' run own args low)
          fun u h => .done ⟨74, .inl rfl, h⟩
      refine Served.block (Compact.long bench code user run args lo (by omega))
        fun u ⟨run, args, h⟩ => ?_
      rcases Nat.lt_or_ge n (2 ^ 16) with hi | lo
      · exact Served.block (Compact.medium h code user serves some' run own args lo hi)
          fun u h => .done ⟨142, .inr (.inl rfl), h⟩
      exact Served.block (Compact.wide h code user serves some' run own args lo small)
        fun u h => .done ⟨210, .inr (.inr (.inl rfl)), h⟩
    refine asked.bind fun u ⟨ret, place, m, h, at_, u0, u3, u1, u7, stored⟩ => ?_
    obtain ⟨source, apart⟩ := h.source own (n := (CompactSize.encode (UInt64.ofNat n)).length)
      (by omega)
    refine h.write serves at_ le_rfl
      (by rcases place with rfl | rfl | rfl | rfl <;> decide) u0 u3
      u1 (by rw [u7]; exact ⟨bytes.2.trans (by decide), by decide⟩) source apart
      (stored_argument stored (by omega)) (List.length_append ▸ short) (by omega) (by omega)
      (of_decide_eq_true rfl) (by decide) fun t run t3 h => ?_
    exact Served.block (Compact.leave (.head _) h code user enter.canonical place run t3)
      fun v ⟨run, v0, vm⟩ => .done (close (vm ▸ h.weaken (by omega)) run v0)
  have size := CompactSize.encodeFixedWidth_length 8 (UInt64.ofNat n)
  rw [count_huge lo (by omega), List.length_append, List.length_append, size,
    List.length_singleton] at short
  refine Served.block (Compact.long bench code user run args (by omega) (by omega))
    fun t ⟨run, args, h⟩ => ?_
  refine Served.block (Compact.huge h code user serves some' run own args lo small)
    fun u ⟨m, h, at_, u0, u3, u1, u7, stored⟩ => ?_
  obtain ⟨source, apart⟩ := h.source own (n := 1) (by decide)
  refine h.write (input := [0xff]) serves at_ le_rfl (by decide) u0 u3 u1
    (by rw [u7]; decide) source apart (stored_argument stored (by decide))
    (short.le (by rw [List.length_singleton]; omega)) (by decide) (by omega)
    (of_decide_eq_true rfl) (by decide) fun t run t3 h => ?_
  refine Served.block (Compact.rest h code user serves some' run own t3)
    fun u ⟨m, h, at_, u0, u3, u1, u7, stored⟩ => ?_
  obtain ⟨source, apart⟩ := h.source own (n := 8) le_rfl
  refine h.write (input := CompactSize.encodeFixedWidth 8 (UInt64.ofNat n)) serves at_
    le_rfl (by decide) u0 u3 (by rw [u1, size]; rfl) (by rw [u7, size]; decide)
    (by rw [size]; exact source) (by rw [size]; exact apart) (stored_argument stored (by omega))
    (short.le (by rw [List.length_append, size, List.length_singleton]))
    (by omega) (by omega) (of_decide_eq_true rfl) (by decide) fun t run t3 h => ?_
  rw [List.append_assoc, ← count_huge lo (by omega)] at h
  exact Served.block (Compact.leave (by field_mem) h code user enter.canonical
    (.inr (.inr (.inr rfl))) run t3)
    fun v ⟨run, v0, vm⟩ => .done (close (vm ▸ h.weaken (by omega)) run v0)

end BtcLean.Impl.ISA.X86.Wire
