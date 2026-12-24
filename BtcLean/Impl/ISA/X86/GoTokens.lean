import BtcLean.Impl.ISA.RV64.DeletionRunning
import BtcLean.Impl.ISA.Spend.KeyHashTokens
import BtcLean.Impl.ISA.X86.GoKept
import BtcLean.Impl.ISA.X86.GoOpcodes
import BtcLean.Impl.ISA.X86.NextSuccessAccess
import BtcLean.Impl.ISA.X86.OneByte

/-!
  # A Go routine reads the next opcode of a script on x86-64

  A routine that walks over a script keeps the tokenizer record in its frame.
  Each call of Next changes the record, one spill slot of the caller and the
  stack below the frame.

  Checked claims:
  * At the end of the script Next returns false, and the record stays as it is.
  * Before the end Next returns true, moves the cursor behind the opcode and
    stores the table entry of the opcode.
  * In both cases the routine keeps its other known words.
-/

namespace BtcLean.Impl.ISA.X86

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE store64 DisjointRead)
open BtcLean.Impl.Btcd.RiscV.Tokenizer (signed32)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.Segwit (Fields Avoid)
open BtcLean.Impl.ISA.Tokenizer
open BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Script (Token)

/-- The known fields of the tokenizer record at the offset `off` of a frame:
the script slice, the cursor and the empty error. -/
abbrev tokens (off : Nat) (data : Word) (size cap pos : Nat) : Fields :=
  [(off, 8, data), (off + 8, 8, word size), (off + 16, 8, word cap), (off + 28, 4, word pos),
    (off + 72, 8, 0)]

private theorem place (sp : Word) (a b : Nat) : sp + word a + word b = sp + word (a + b) := by
  rw [BitVec.add_assoc, word, word, word, ← BitVec.ofNat_add]

/-- The stored cursor as an unsigned word. -/
private theorem cursor {m : Memory} {a : Word} {n : Nat} (small : n < 2 ^ 31)
    (slot : signed32 (readLE m a 4) = (n : Int)) : readLE m a 4 = word n := by
  have low : (readLE m a 4).truncate 32 = BitVec.ofNat 32 n := by
    apply BitVec.eq_of_toInt_eq
    rw [← BitVec.ofInt_natCast, BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)]
    exact slot
  rw [← Next.readFour, low]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_setWidth, word, BitVec.toNat_ofNat, BitVec.toNat_ofNat]
  omega

variable {p : Permissions} {H : GoHeap} {L : Layout} {sp g ret data : Word}
  {depth cost off pos cap : Nat} {I : Word → Prop} {start first m : Memory} {l : Fields}
  {u : State} {bytes : List UInt8}

/-- The situation at the entry of Next. All addresses are relative to the end
of the stack that Next uses. -/
private structure Site (p : Permissions) (H : GoHeap) (L : Layout) (sp g : Word) (depth : Nat)
    (I : Word → Prop) (start first : Memory) (l : Fields) (cost off : Nat) (data : Word)
    (bytes : List UInt8) (pos cap : Nat) (u : State) : Prop where
  kept : Kept p H L sp g depth I start first (tokens off data bytes.length cap pos ++ l) cost
    u.mem
  area : GoFrame p H ⟨sp - word 120, 0, 120 + L.top⟩ g I start u.mem
  entry : Next.EntryAccess p u.regs
  input : Input u.mem (u.regs 0) data btcdAMD64Slot btcdAMD64OpcodesBase btcdAMD64SuccessBase
    btcdAMD64Barrier bytes pos cap
  script : Span (StackArea.mk (sp - word 120) 0 (120 + L.top)).Off data bytes.length
  low : u.regs 4 - 8 = sp - word 120 + word 104
  back : u.regs 4 = sp - word 120 + word 112
  spill : Next.frame (u.regs 4) + 120 = sp - word 120 + word 120
  entrySlot : Next.frame (u.regs 4) + 72 = sp - word 120 + word 72
  tok : u.regs 0 = sp - word 120 + word (120 + off)
  guard : (readLE u.mem (u.regs 14 + 16) 8).toNat < (u.regs 4).toNat

/-- A CALL of Next with the record at `off` gives this situation. -/
private theorem Enters.site (at_ : Enters btcdAMD64NextBase ret sp g m u) (user : Canonical p)
    (h : Kept p H L sp g depth I start first (tokens off data bytes.length cap pos ++ l) cost m)
    (text : Linked p I start (btcdAMD64NextBase, btcdAMD64Next)) (tables : Opcodes p I start)
    (deep : 120 ≤ depth) (tok : u.regs 0 = sp + word off) (fits : 8 ≤ off ∧ off + 88 ≤ L.frame)
    (script : Source p H ⟨sp, depth, L.top⟩ m data bytes.length) (stored : Stored data bytes m)
    (short : pos < 2 ^ 31) :
    Site p H L sp g depth I start first l cost off data bytes pos cap u := by
  have hidden := at_.hidden h.frame (by omega)
  have mid : Kept p H L sp g depth I start first (tokens off data bytes.length cap pos ++ l) cost
      u.mem := by
    simpa using h.step (rs := []) hidden (fun q mem => ⟨h.inside q mem, nofun⟩) nofun
  have area : GoFrame p H ⟨sp - word 120, 0, 120 + L.top⟩ g I start u.mem :=
    mid.frame.callee (k := 120) (d := 0) (top := 120 + L.top) deep le_rfl rfl
  have reads {k n : Nat} (inner : k + n ≤ 120 + L.top) :
      UserSpan p.readable (sp - word 120 + word k) n :=
    user.read (area.held.high area.held.read inner)
  have here : sp = sp - word 120 + word 120 := (BitVec.sub_add_cancel _ _).symm
  have low : u.regs 4 - 8 = sp - word 120 + word 104 := by
    rw [at_.1.stack, word, word]
    bv_decide
  have back : u.regs 4 = sp - word 120 + word 112 := by
    rw [at_.1.stack, word, word]
    bv_decide
  have rec' : u.regs 0 = sp - word 120 + word (120 + off) := by
    rw [tok, ← place, ← here]
  have top : L.frame ≤ L.top := by unfold Layout.top; omega
  have bytes' : Stored data bytes u.mem := fun i hi =>
    (hidden.kept _ (script.2.1.2 i hi) nofun).trans (stored i hi)
  have live := tables.now mid.frame
  have word28 := mid.holds (off + 28, 4, word pos) (by field_mem)
  have room := mid.guard (k := 0) (by unfold Layout.top; omega)
  refine {
    kept := mid
    area := area
    entry := {
      text := text.1
      guard := by rw [at_.1.thread]; exact user.read mid.frame.guard.2.1
      spill := by
        rw [low]
        exact user.write (area.held.high area.held.write (show 104 + 8 ≤ 120 + L.top by omega))
      saved := by rw [low]; exact reads (by omega)
      link := by rw [back]; exact reads (by omega)
      read := by rw [rec']; exact reads (by omega) }
    input := {
      view := {
        basePtr := by rw [tok]; exact mid.holds (off, 8, data) (by field_mem)
        size := by rw [tok]; erw [place sp off 8]; exact mid.holds (off + 8, 8, _) (by field_mem)
        cursor := by
          rw [tok]
          erw [place sp off 28, word28]
          rw [signed32, word, BitVec.truncate, BitVec.setWidth_ofNat_of_le (by decide),
            ← BitVec.ofInt_natCast]
          exact BitVec.toInt_ofInt_eq_self (by decide) (by omega) (by omega)
        contents := bytes' }
      live := live.1
      capacity := by
        rw [tok]
        erw [place sp off 16]
        exact mid.holds (off + 16, 8, _) (by field_mem)
      clear := by rw [tok]; erw [place sp off 72]; exact mid.holds (off + 72, 8, 0) (by field_mem)
      disabled := live.2 }
    script := script.2.2.mono fun _ s => h.frame.held.off_callee s deep le_rfl
    low := low
    back := back
    spill := by
      rw [Next.frame, at_.1.stack, word]
      bv_decide
    entrySlot := by
      rw [Next.frame, at_.1.stack, word, word]
      bv_decide
    tok := rec'
    guard := by
      have down : (sp - 8).toNat = sp.toNat - 8 :=
        StackArea.below_nat (k := 8) (by omega)
      rw [at_.1.thread, at_.1.stack, down]
      omega }

/-- A slot of Next misses the record, the script and the tables. -/
private theorem Site.slot (s : Site p H L sp g depth I start first l cost off data bytes pos cap u)
    (tables : Opcodes p I start) (fits : off + 88 ≤ L.frame) {k : Nat}
    (away : k + 8 ≤ 120 + off) : StackSlot (sp - word 120 + word k) (u.regs 0) data btcdAMD64Slot
      btcdAMD64OpcodesBase btcdAMD64SuccessBase btcdAMD64Barrier bytes.length := by
  have top : L.frame + 8 ≤ L.top := by unfold Layout.top; omega
  have input {x : Word} {n : Nat} (r : Span (fun x => p.readable x ∧ I x) x n) :
      DisjointRead (sp - word 120 + word k) 8 x n :=
    s.area.apart (r.mono fun _ q => q.2) (by dsimp only; omega)
  refine ⟨?_, ⟨s.area.held.apart s.script (by dsimp only; omega), input tables.slot,
    input tables.records, input tables.hits⟩, input tables.barrier⟩
  rw [s.tok]
  exact s.area.clear (.inl away) (by dsimp only; omega) (by dsimp only; omega)

/-- What Next writes. -/
private theorem Site.wrote (s : Site p H L sp g depth I start first l cost off data bytes pos cap u)
    (deep : 120 ≤ depth) (fits : off + 88 ≤ L.frame) (avoid : Avoid l [(0, 8), (off, 88)] L.top)
    {heap : Memory} (writes : Changes [(u.regs 4 - 8, 8), (Next.frame (u.regs 4) + 120, 8),
      (Next.frame (u.regs 4) + 72, 8), (u.regs 0, 88)] u.mem heap) :
    Kept p H L sp g depth I start first l cost heap := by
  refine (s.kept.forget fun q mem => List.mem_append_right _ mem).wrote (k := 120)
    (rs := [(0, 8), (off, 88)]) writes deep (fun w mem => ?_) avoid ?_
  · simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
    rcases mem with rfl | rfl | rfl | rfl
    · exact .inl ⟨104, s.low, by simp⟩
    · refine .inr ⟨_, .head _, 0, ?_, by simp⟩
      dsimp only
      rw [s.spill, BitVec.sub_add_cancel, word]
      simp
    · exact .inl ⟨72, s.entrySlot, by simp⟩
    refine .inr ⟨_, .tail _ (.head _), 0, ?_, by simp⟩
    dsimp only
    rw [s.tok, ← place, BitVec.sub_add_cancel, word]
    simp
  intro r mem
  simp only [List.mem_cons, List.not_mem_nil, or_false] at mem
  rcases mem with rfl | rfl <;> left <;> dsimp only <;> omega

/-- At the end of the script Next returns false. -/
theorem Kept.exhausted (user : Canonical p)
    (h : Kept p H L sp g depth I start first (tokens off data bytes.length cap pos ++ l) cost m)
    (at_ : Enters btcdAMD64NextBase ret sp g m u)
    (text : Linked p I start (btcdAMD64NextBase, btcdAMD64Next)) (tables : Opcodes p I start)
    (deep : 120 ≤ depth) (canonical : ret.toNat < 2 ^ 47) (tok : u.regs 0 = sp + word off)
    (fits : 8 ≤ off ∧ off + 88 ≤ L.frame) (avoid : Avoid l [(0, 8), (off, 88)] L.top)
    (script : Source p H ⟨sp, depth, L.top⟩ m data bytes.length) (stored : Stored data bytes m)
    (bound : bytes.length < 2 ^ 31) (last : pos = bytes.length) :
    CheckedArrives p u fun t => Runs ret sp g t ∧ t.regs 0 = 0 ∧
      Kept p H L sp g depth I start first l cost t.mem := by
  have s := at_.site user h text tables deep tok fits script stored (by omega)
  have miss := s.area.apart (b := btcdAMD64NextBase) text.2.1 (off := 104) (k := 8)
    (show 104 + 8 ≤ 120 + L.top by omega)
  have run := Next.checked_stopped u.regs u.flags u.mem u.fsBase s.entry (text.now s.kept.frame)
    s.guard (by rw [s.low]; exact miss) (by rw [s.low]; exact (s.slot tables fits.2 (k := 104)
      (by omega)).1) (by rwa [at_.link])
    (stopped_at_end s.input.view bound (by omega))
  obtain ⟨first', t, path, pc, stack, _, thread, _, low, high, no, mem⟩ := run.arrives
  refine from_pc at_.1.pc ⟨first', t, path,
    at_.back ⟨pc, stack, thread, low.trans at_.1.low, high.trans at_.1.high⟩, no, ?_⟩
  refine s.wrote deep fits.2 avoid ?_
  rw [mem]
  exact .store (off := 0) (.head _) (by decide) (BitVec.add_zero _).symm _ _

/-- Before the end of the script Next returns true and moves the cursor. -/
theorem Kept.read {tok : Token} {rest : List UInt8} (user : Canonical p)
    (h : Kept p H L sp g depth I start first (tokens off data bytes.length cap pos ++ l) cost m)
    (at_ : Enters btcdAMD64NextBase ret sp g m u)
    (text : Linked p I start (btcdAMD64NextBase, btcdAMD64Next)) (tables : Opcodes p I start)
    (deep : 120 ≤ depth) (canonical : ret.toNat < 2 ^ 47) (here : u.regs 0 = sp + word off)
    (fits : 8 ≤ off ∧ off + 88 ≤ L.frame) (avoid : Avoid l [(0, 8), (off, 88)] L.top)
    (script : Source p H ⟨sp, depth, L.top⟩ m data bytes.length) (stored : Stored data bytes m)
    (bound : bytes.length < 2 ^ 31) (room : bytes.length ≤ cap ∧ cap < 2 ^ 63)
    (lt : pos < bytes.length)
    (parsed : Token.read bytes[pos] (bytes.drop (pos + 1)) = some (tok, rest)) :
    CheckedArrives p u fun t => Runs ret sp g t ∧ t.regs 0 = 1 ∧
      Kept p H L sp g depth I start first
        ((off + 40, 8, record btcdAMD64OpcodesBase tok.opcode) ::
          tokens off data bytes.length cap (pos + tok.byteSize) ++ l) cost t.mem := by
  have s := at_.site user h text tables deep here fits script stored (by omega)
  have top : L.frame + 8 ≤ L.top := by unfold Layout.top; omega
  have miss {k n : Nat} (inner : k + n ≤ 120 + L.top) :=
    s.area.apart (b := btcdAMD64NextBase) text.2.1 (off := k) (k := n) inner
  have object {x : Word} {n : Nat} (r : Span I x n) : DisjointRead (u.regs 0) 88 x n := by
    rw [s.tok]
    exact s.area.apart r (by dsimp only; omega)
  have write {k n : Nat} (inner : k + n ≤ 120 + L.top) :
      UserSpan p.writable (sp - word 120 + word k) n :=
    user.write (s.area.held.high s.area.held.write inner)
  have access : Next.PushAccess p u.regs u.mem data bytes pos cap lt := {
    bound := bound
    fits := room.1
    limit := room.2
    entry := s.entry
    lookup := (tables.lookup user script.1 _).1
    write := by rw [s.tok]; exact write (by omega)
    save := by rw [s.spill]; exact write (by omega)
    recordRW := by
      rw [s.entrySlot]
      exact ⟨write (by omega), user.read (s.area.held.high s.area.held.read
        (show 72 + 8 ≤ 120 + L.top by omega))⟩
    barrier := user.read (tables.barrier.mono fun _ q => q.1)
    mapped := text.now s.kept.frame
    stack := s.guard
    canonical := by rwa [at_.link]
    ret := by
      rw [s.tok, s.back]
      exact s.area.clear (.inr (by omega)) (by dsimp only; omega) (by dsimp only; omega)
    input := s.input
    link := by rw [s.low]; exact s.slot tables fits.2 (by omega)
    spill := by rw [s.spill]; exact s.slot tables fits.2 (by omega)
    recordSlot := by rw [s.entrySlot]; exact s.slot tables fits.2 (by omega)
    safe := ⟨by
      rw [s.tok]
      exact s.area.held.apart s.script (by dsimp only; omega),
      object (tables.slot.mono fun _ q => q.2), object (tables.records.mono fun _ q => q.2),
      object (tables.hits.mono fun _ q => q.2)⟩
    flag := object (tables.barrier.mono fun _ q => q.2)
    code := by rw [s.low]; exact miss (by omega)
    text := object text.2.1
    extra := by rw [s.spill]; exact miss (by omega)
    recordCode := by rw [s.entrySlot]; exact miss (by omega)
    zero := ⟨at_.1.low, at_.1.high⟩ }
  obtain ⟨first', t, path, pc, stack, _, thread, _, low, high, yes, same, _, out⟩ :=
    (Next.checked_of_read access u.flags u.fsBase parsed).arrives
  refine from_pc at_.1.pc ⟨first', t, path,
    at_.back ⟨pc, stack, thread, low.trans at_.1.low, high.trans at_.1.high⟩, yes, ?_⟩
  have writes : Changes [(u.regs 4 - 8, 8), (Next.frame (u.regs 4) + 120, 8),
      (Next.frame (u.regs 4) + 72, 8), (u.regs 0, 88)] u.mem t.mem := by
    intro x off
    have byte {b : Word} {n : Nat} (mem : (b, n) ∈ [(u.regs 4 - 8, 8),
        (Next.frame (u.regs 4) + 120, 8), (Next.frame (u.regs 4) + 72, 8), (u.regs 0, 88)]) :
        DisjointRead b n x 1 := by
      intro i hi
      obtain rfl : i = 0 := by omega
      simpa using off _ mem
    have one := congrArg (BitVec.truncate 8) (same x 1 (byte (by simp)) (byte (by simp))
      (byte (by simp)) (byte (by simp)))
    simpa [readLE] using one
  have next := s.wrote deep fits.2 avoid writes
  obtain ⟨_, _, input, _, entry, _⟩ := out
  have moved := (Spend.tokenCursor lt parsed).1
  rw [moved] at input
  rw [here] at input entry
  have limit : pos + tok.byteSize ≤ bytes.length := by omega
  refine { next with
    holds := fun q mem => ?_
    inside := fun q mem => ?_ }
  · simp only [List.cons_append, List.nil_append, List.mem_cons] at mem
    rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | mem
    · exact (congrArg (readLE t.mem · 8) (place sp off 40).symm).trans entry
    · exact input.view.basePtr
    · exact (congrArg (readLE t.mem · 8) (place sp off 8).symm).trans input.view.size
    · exact (congrArg (readLE t.mem · 8) (place sp off 16).symm).trans input.capacity
    · exact (congrArg (readLE t.mem · 4) (place sp off 28).symm).trans
        (cursor (by omega) input.view.cursor)
    · exact (congrArg (readLE t.mem · 8) (place sp off 72).symm).trans input.clear
    exact next.holds q mem
  simp only [List.cons_append, List.nil_append, List.mem_cons] at mem
  rcases mem with rfl | rfl | rfl | rfl | rfl | rfl | mem
  all_goals first | exact next.inside q mem | (dsimp only; omega)

end BtcLean.Impl.ISA.X86
