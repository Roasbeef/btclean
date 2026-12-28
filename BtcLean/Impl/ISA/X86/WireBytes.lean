import BtcLean.Impl.ISA.X86.WireCompact

/-!
  # WriteVarBytesBuf on x86-64

  btcd writes every script as its length and its bytes. The length goes through
  WriteVarIntBuf, and the bytes go to the writer directly from the script.

  Checked claims:
  * Every run from the entry appends the CompactSize length and the bytes of
    the slice, and returns a nil error. The slice may be empty.
-/

namespace BtcLean.Impl.ISA.X86.Wire

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.Segwit (Fields)
open BtcLean.Impl.ISA.SpendImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Serialize
open BtcLean.Impl.ISA.Wire (Port)

set_option maxRecDepth 32768

namespace Bytes

/-- The linked address of the routine. -/
abbrev here : Word := btcdAMD64WriteVarBytesBufBase

/-- The frame of the routine and its nine argument slots. -/
abbrev layout : Layout := ⟨64, 72⟩

/-- The arguments of the routine: the writer, a slice of `n` bytes at `src` and
the buffer. -/
structure Args (w : Port) (b src cap : Word) (n : Nat) (s : State) : Prop where
  /-- The method table. -/
  tab : s.regs 0 = w.tab
  /-- The object behind the writer. -/
  sink : s.regs 3 = w.sink
  /-- The bytes. -/
  ptr : s.regs 7 = src
  /-- Their number. -/
  size : s.regs 6 = word n
  /-- The capacity of the slice. -/
  room : s.regs 8 = cap
  /-- The buffer. -/
  buffer : s.regs 9 = b
  /-- Its length. -/
  len : s.regs 10 = 8
  /-- Its capacity. -/
  limit : s.regs 11 = 8

/-- The words that the routine saves. -/
abbrev saved (w : Port) (src cap link : Word) (n : Nat) : Fields :=
  [(72, 8, w.tab), (80, 8, w.sink), (96, 8, src), (104, 8, word n), (112, 8, cap), (64, 8, link)]

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {sp g b src cap link : Word}
  {depth d n cost : Nat} {I : Word → Prop} {start first : Memory} {msg : List UInt8} {s : State}

/-- The routine saves its arguments and writes the length. -/
theorem begin (h : Bench p H layout w sp g depth I start first [(64, 8, link)] cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytesBuf)) (user : Canonical p)
    (deep : 8 ≤ depth) (run : Runs here (sp + word 64) g s) (args : Args w b src cap n s) :
    CheckedArrives p s fun u => ∃ m,
      Bench p H layout w sp g depth I start first (saved w src cap link n) cost msg m ∧
      Enters btcdAMD64WriteVarIntBufBase (here + 61) sp g m u ∧ Compact.Args w b n u := by
  obtain ⟨r0, r3, r7, r6, r8, r9, r10, r11⟩ := args
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_open user code k text run 64 56 [(64, 8, link)]
  go_put user code k text 120 8 (s.regs 9) rfl
  go_step text run [r8]
  go_put user code k text 112 8 cap rfl
  go_step text run [r6]
  go_put user code k text 104 8 (word n) rfl
  go_step text run [r7]
  go_put user code k text 96 8 src rfl
  go_step text run [r3]
  go_put user code k text 80 8 (w.sink) rfl
  go_step text run [r0]
  go_put user code k text 72 8 (w.tab) rfl
  go_step text run []
  go_forget k (saved w src cap link n)
  exact ⟨k.below user deep, by dsimp only; decide, _, .refl, _, h.turn k,
    ⟨⟨by dsimp only; decide, rfl, run.thread, run.low, run.high⟩, rfl⟩, r0, r3, r6, r9, r10, r11⟩

/-- The routine passes the slice to the Write method. -/
theorem payload
    (h : Bench p H layout w sp g depth I start first (saved w src cap link n) cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytesBuf)) (user : Canonical p)
    (serves : w.Serves p lib H d I start)
    (deep : 8 ≤ depth) (run : Runs (here + 61) sp g s) (ok : s.regs 0 = 0) :
    CheckedArrives p s fun u =>
      Enters w.kind.entry (here + 106) sp g s.mem u ∧ u.regs 0 = w.sink ∧
      u.regs 3 = src ∧ u.regs 1 = word n ∧ u.regs 7 = cap := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  refine from_pc run.pc ?_
  go_step text run [ok]
  rw [ite_eq_left (by decide)]
  go_step text run [known% k 72 8 (w.tab), known% k 80 8 (w.sink), known% k 96 8 src,
    known% k 104 8 (word n), known% k 112 8 cap, (h.method user serves).2]
  exact ⟨k.get user 72 8 (by decide), (h.method user serves).1, k.get user 80 8 (by decide),
    k.get user 96 8 (by decide), k.get user 104 8 (by decide), k.get user 112 8 (by decide),
    k.below user deep, w.kind.entry_low, _, .refl,
    ⟨⟨rfl, rfl, run.thread, run.low, run.high⟩, rfl⟩, rfl, rfl, rfl, rfl⟩

/-- The routine returns what the Write method answered. -/
theorem leave {l : Fields} (mem : (64, 8, link) ∈ l)
    (h : Bench p H layout w sp g depth I start first l cost msg s.mem)
    (code : Linked p I start (here, btcdAMD64WriteVarBytesBuf)) (user : Canonical p)
    (canonical : link.toNat < 2 ^ 47) (run : Runs (here + 106) sp g s) (r3 : s.regs 3 = 0) :
    CheckedArrives p s fun u => Runs link (sp + word 72) g u ∧ u.regs 0 = 0 ∧
      u.mem = s.mem := by
  have ex := code.1
  have k := h.kept
  have text := code.now k.frame
  dsimp only at text ex
  have link' : readLE s.mem (sp + 64#64) 8 = link := k.holds _ mem
  refine from_pc run.pc ?_
  go_step text run [link', r3]
  exact ⟨k.get user 56 8 (by decide), k.get user 64 8 (by decide), canonical,
    ⟨rfl, rfl, run.thread, run.low, run.high⟩, trivial⟩

end Bytes

variable {p : Permissions} {lib : Library} {H : GoHeap} {w : Port} {b src cap : Word}
  {depth d : Nat} {I : Word → Prop} {start : Memory} {msg input : List UInt8} {s : State}

/-- Every run from the entry appends the length and the bytes of the slice. -/
theorem bytes_run
    (enter : GoEnter p H depth 80 Bytes.here btcdAMD64WriteVarBytesBuf I start s)
    (codes : Codes p I start)
    (serves : w.Serves p lib H d I start) (deep : 120 + d ≤ depth)
    (desk : Desk p H ⟨s.regs 4, depth, 80⟩ I w msg s.mem) (own : (b, 8) ∈ w.owns)
    (args : Bytes.Args w b src cap input.length s)
    (enough : input.length ≤ cap.toNat ∧ cap.toNat < 2 ^ 63)
    (read : Span p.readable src input.length) (fixed : Span I src input.length)
    (bytes : ShaReply.argument start src (word input.length) = input)
    (short : w.kind.Fits
      (msg ++ CompactSize.encode (UInt64.ofNat input.length) ++ input).length)
    (small : input.length < 2 ^ 63)
    (cash : 3 * w.kind.fee ≤ H.room s.mem) :
    Served p lib (Wrote p H w 72 (3 * w.kind.fee)
      (msg ++ CompactSize.encode (UInt64.ofNat input.length) ++ input) s) s := by
  have user := codes.1
  have code := codes.2 (btcdAMD64WriteVarBytesBufBase, btcdAMD64WriteVarBytesBuf)
    (by simp [bodies, texts])
  have inner := codes.2 (btcdAMD64WriteVarIntBufBase, btcdAMD64WriteVarIntBuf)
    (by simp [bodies, texts])
  have some' : 8 ≤ 56 + d := by omega
  obtain ⟨sp, run, bench, close⟩ := Bench.seat (L := Bytes.layout) (d := 56 + d) enter desk
    (show 64 + (56 + d) ≤ depth by omega) (by decide)
  refine Served.block (Bytes.begin bench code user some' run args)
    fun t ⟨m, h, at_, args⟩ => ?_
  have calls : 8 + (48 + d) ≤ 56 + d := by omega
  refine (compact_run (at_.enter h.kept.frame inner calls (by decide) (by decide)) codes serves
    le_rfl (h.lend at_ calls (by decide)) own args small
    (short.le (by rw [List.length_append (bs := input)]; omega))
    ((h.room (by omega)).trans (at_.room h.kept.frame some'))).bind fun u wrote => ?_
  have h := h.nest at_ some' wrote (of_decide_eq_true rfl) (by decide)
  refine Served.block (Bytes.payload h code user serves some' (at_.back wrote.1) wrote.2.1)
    fun v ⟨at_, v0, v3, v1, v7⟩ => ?_
  have span : (word input.length).toNat = input.length := Nat.mod_eq_of_lt (by omega)
  refine h.write serves at_ (by omega) (by decide) v0 v3 v1 (by rw [v7]; exact enough)
    (.input h.kept.frame read fixed) (fun r mem i hi =>
      (h.desk.sink.owned r mem).apart _ (fixed.2 i hi))
    (by rw [h.kept.frame.argument (by rw [span]; exact fixed)]; exact bytes)
    (List.length_append ▸ short) (by omega) (by omega)
    (of_decide_eq_true rfl) (by decide) fun x run x3 h => ?_
  exact Served.block (Bytes.leave (by field_mem) h code user enter.canonical run x3)
    fun y ⟨run, y0, ym⟩ => .done (close (ym ▸ h.weaken (by omega)) run y0)

end BtcLean.Impl.ISA.X86.Wire
