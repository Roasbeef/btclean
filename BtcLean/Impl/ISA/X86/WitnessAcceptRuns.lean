import BtcLean.Impl.ISA.X86.GoCompares
import BtcLean.Impl.ISA.X86.WitnessAcceptEnd
import BtcLean.Impl.ISA.X86.WitnessAcceptGiven
import BtcLean.Impl.ISA.X86.WitnessStartTools

/-!
  # verifyWitnessProgram for a later version on x86-64

  Checked claims:
  * `accept_run`: for a program of a version from 1 to 16 that is no Taproot spend, the
    function returns nil. It changes only its frame and the heap, so the main stack is the
    same.
-/

namespace BtcLean.Impl.ISA.X86.WitnessStart

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Multisig (Item)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (ErrorCode)
open BtcLean.Impl.ISA.X86.PayToHash (Engine texts)

set_option maxRecDepth 32768

/-- The function is at the offset `off`, before any call that takes heap. -/
structure Choosing (p : Permissions) (H : GoHeap) (sp g vm main wit cap link data flags mark : Word)
    (depth count size n : Nat) (I : Word → Prop) (start first : Memory) (x : Item) (off : Nat)
    (s : State) : Prop where
  /-- The place. -/
  run : Runs (here + word off) sp g s
  /-- The frame. -/
  stage : Stage p H layout [] sp g depth I start first (spilled vm wit cap link count) 0 s.mem
  /-- The engine. -/
  engine : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main
    (laterFields flags mark main data size n)
  /-- The inputs. -/
  later : Later p I s.mem main data flags mark size n x

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g link vm main wit cap data flags mark : Word} {depth count size n d fee e turn : Nat}
  {off next : Nat} {I : Word → Prop} {start first : Memory} {s u : State} {x : Item}

/-- The function has returned nil. -/
def Accepted (p : Permissions) (H : GoHeap) (sp g link : Word) (depth : Nat) (I : Word → Prop)
    (start first : Memory) (t : State) : Prop :=
  (Runs link (sp + word 392) g t ∧
    Stage p H layout [] sp g depth I start first [(384, 8, link)] (H.charge 24 + H.charge 24)
      t.mem) ∧ t.regs 0 = 0

/-- A block without a store. -/
theorem Choosing.move
    (S : Choosing p H sp g vm main wit cap link data flags mark depth count size n I start first x
      off s) (run : Runs (here + word next) sp g u) (same : u.mem = s.mem) :
    Choosing p H sp g vm main wit cap link data flags mark depth count size n I start first x next
      u :=
  ⟨run, same ▸ S.stage, same ▸ S.engine, same ▸ S.later⟩

/-- The return without a call. -/
theorem Choosing.leaves
    (S : Choosing p H sp g vm main wit cap link data flags mark depth count size n I start first x
      off s) (run : Runs link (sp + word 392) g u ∧ u.regs 0 = 0 ∧ u.mem = s.mem) :
    Accepted p H sp g link depth I start first u := by
  refine ⟨⟨run.1, ?_⟩, run.2.1⟩
  rw [run.2.2]
  refine (S.stage.weaken (Nat.zero_le _)).forget fun q one => ?_
  obtain rfl := List.mem_singleton.mp one
  exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))

/-- After the test of the main stack. -/
theorem Choosing.finishes (T : Tools p lib H d fee e turn I start)
    (S : Choosing p H sp g vm main wit cap link data flags mark depth count size n I start first x
      1953 s) (deep : 56 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (rich : H.charge 24 + H.charge 24 ≤ H.room s.mem) :
    Served p lib (Accepted p H sp g link depth I start first) s := by
  have user := T.image.user
  obtain ⟨run, b, E, L⟩ := S
  by_cases many : 2 ≤ n
  · exact .block (nil_later b.kept E T.code user canonical run L.program.1 many L.small.1.2)
      fun u there => .done (Choosing.leaves ⟨run, b, E, L⟩ there)
  obtain rfl : n = 1 := by have := L.small.1.1; omega
  refine .block (asks_items b.kept E T.code user (by omega) run L.program.1) fun u ⟨at_, u0⟩ => ?_
  obtain ⟨byte, bytes, _⟩ := L.one
  have all : ∀ y ∈ [x], y.bytes.length = 1 := by simp [bytes]
  refine (sized (rest := [x]) T.image T.code T.calls T.error
    (b.kept.forget (l' := [(384, 8, link)]) fun q one => by
      obtain rfl := List.mem_singleton.mp one
      exact .tail _ (.tail _ (.tail _ (.tail _ (.head _))))) E ⟨by simp, by simp⟩ deep canonical at_
    u0 (by simp) L.rows (fun y mem => by rw [all y mem]; decide) (by simpa using rich)).mono
    fun t ⟨run, k, out⟩ => ?_
  have k := b.turn k
  rcases out with ⟨nil, _⟩ | ⟨_, y, mem, long⟩
  · exact ⟨⟨run, by simpa using k⟩, nil⟩
  · rw [all y mem] at long
    omega

/-- The default case. -/
theorem Choosing.accepts (T : Tools p lib H d fee e turn I start)
    (S : Choosing p H sp g vm main wit cap link data flags mark depth count size n I start first x
      1733 s) (r0 : s.regs 0 = vm) (deep : 56 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (rich : H.charge 24 + H.charge 24 ≤ H.room s.mem) :
    Served p lib (Accepted p H sp g link depth I start first) s := by
  obtain ⟨byte, single⟩ := S.later.single T.image.user S.engine
  exact .block (WitnessStart.accepts S.stage.kept S.engine T.code T.image.user S.run r0 single
    S.later.allowed) fun u ⟨run, same⟩ =>
      (S.move run same).finishes T deep canonical (same ▸ rich)

/-- A program of version 1 with two bytes. -/
theorem Choosing.compares (T : Tools p lib H d fee e turn I start)
    (S : Choosing p H sp g vm main wit cap link data flags mark depth count 2 1 I start first x
      1605 s) (regs : s.regs 0 = vm ∧ s.regs 2 = data ∧ s.regs 6 = word 2)
    (deep : 56 + d ≤ depth) (canonical : link.toNat < 2 ^ 47)
    (rich : H.charge 24 + H.charge 24 ≤ H.room s.mem) :
    Served p lib (Accepted p H sp g link depth I start first) s := by
  have user := T.image.user
  obtain ⟨run, b, E, L⟩ := S
  refine .block (anchors b.kept E T.code user (by omega) run regs.1 regs.2.1 regs.2.2)
    fun u ⟨m, k, at_, u0, u3, u1, held⟩ => ?_
  have inner : 8 + 0 ≤ depth := by omega
  have span := L.program.2
  have place : Source p H ⟨sp, depth, layout.top⟩ m data 2 :=
    ⟨span.mono fun _ s => s.1, span.mono fun _ s => k.frame.safe _ s.2,
      span.mono fun _ s => k.frame.off _ s.2⟩
  have frame : UserSpan p.readable (sp + word 138) 2 := k.get user 138 2 (by decide)
  have hidden := at_.hidden k.frame (by omega)
  have slot := k.frame.slot (off := 138) (k := 2) (show 138 + 2 ≤ layout.top by decide)
  have code1 := T.image.code
  let there : List UInt8 := [⟨u.mem data⟩, ⟨u.mem (data + word 1)⟩]
  refine (T.calls.compares I start u there [0x4e, 0x73] (at_.enter k.frame
    (code1 (btcdAMD64MemEqualBase, btcdAMD64MemEqual) (by simp [texts])) inner (by decide)
    (by decide)) (code1 (btcdAMD64MemEqualBodyBase, btcdAMD64MemEqualBody) (by simp [texts]))
    (by rw [u1]; rfl) rfl (by rw [u0]; exact place.1)
    (by rw [u3]; exact frame.mono fun _ s => s.2) (by
      rw [u0]
      intro i lt
      have lt : i < 2 := lt
      interval_cases i
      · exact congrArg u.mem (BitVec.add_zero _)
      · rfl) (by
      rw [u3]
      exact fun i lt => (hidden.kept _ (slot.2 i lt) nofun).trans (held i lt))).run
    fun w ⟨back, mem, answer⟩ => ?_
  have k2 := k.entered at_ (by omega)
  rw [← mem] at k2
  have S : Choosing p H sp g vm main wit cap link data flags mark depth count 2 1 I start first x
      1656 w := ⟨at_.back back, b.turn k2, E.kept k2, L.kept E k2 (b.kept.frame.same)⟩
  have left := k2.effect.grown.room
  replace rich : H.charge 24 + H.charge 24 ≤ H.room w.mem := by omega
  refine .block (anchored S.stage.kept S.engine T.code user S.run (by
    rw [answer]
    split
    · exact .inr rfl
    · exact .inl rfl)) fun y ⟨way, y0, same⟩ => ?_
  rcases way with run | run
  · exact (S.move run same).accepts T y0 deep canonical (same ▸ rich)
  replace S := S.move run same
  obtain ⟨byte, single⟩ := S.later.single user S.engine
  exact .block (accepts_anchor S.stage.kept S.engine T.code user run y0 single)
    fun z ⟨run, same2⟩ =>
      (S.move run same2).finishes T deep canonical (same2 ▸ same ▸ rich)

/-- verifyWitnessProgram for a program with a later version. -/
theorem accept_run
    (enter : GoEnter p H depth 40 here btcdAMD64VerifyWitnessProgram I start s)
    (T : Tools p lib H d fee e turn I start)
    (E : Engine p H ⟨s.regs 4, depth, 40⟩ I s.mem vm main
      (laterFields flags mark main data size n))
    (L : Later p I s.mem main data flags mark size n x) (deep : 440 + d ≤ depth)
    (regs : s.regs 0 = vm ∧ s.regs 3 = wit ∧ s.regs 1 = word count ∧ s.regs 7 = cap)
    (rich : H.charge 24 + H.charge 24 ≤ H.room s.mem) :
    Served p lib (fun t => (Back s t ∧
      GoEffect p writerAssert H (s.regs 4) [(s.regs 4 + 8, 32)] (H.charge 24 + H.charge 24) s.mem
        t.mem) ∧ t.regs 0 = 0) s := by
  have user := T.image.user
  obtain ⟨r0, r3, r1, r7⟩ := regs
  have upper : layout.top ≤ 384 + 40 := by decide
  have fits : 384 + (depth - 384) ≤ depth := by omega
  obtain ⟨sp, down, run, b, close⟩ := Stage.place (L := layout) (d := depth - 384)
    (rs := []) enter fits (by decide)
  have E : Engine p H ⟨sp, depth - 384, layout.top⟩ I s.mem vm main
      (laterFields flags mark main data size n) := by
    subst down
    exact E.callee (k := 384) enter.frame fits upper
  refine Served.mono (post := Accepted p H sp (s.regs 14) _ (depth - 384) I start s.mem) ?_
    fun t ⟨⟨run, b⟩, nil⟩ => ⟨close b run, nil⟩
  change Served p lib _ s
  refine .block (saves b.kept T.code user run r0 r3 r1 r7) fun t ⟨run, k, regs⟩ => ?_
  have left := k.effect.grown.room
  have S : Choosing p H sp (s.regs 14) vm main wit cap (readLE s.mem (s.regs 4) 8) data flags mark
      (depth - 384) count size n I start s.mem x 61 t :=
    ⟨run, b.turn k, E.kept k, L.kept E k fun y mem => enter.frame.same y mem⟩
  have rich : H.charge 24 + H.charge 24 ≤ H.room t.mem := by omega
  have canonical := enter.canonical
  have small := L.small
  refine .block (leaves_zero S.stage.kept S.engine T.code user run regs.1 L.program.1 small.1.1
    small.1.2) fun u ⟨run, ⟨u0, u2, u6⟩, same⟩ => ?_
  replace S := S.move run same
  replace rich : H.charge 24 + H.charge 24 ≤ H.room u.mem := same ▸ rich
  by_cases taproot : n = 1 ∧ size = 32 ∧ mark = 0
  · obtain ⟨rfl, rfl, rfl⟩ := taproot
    refine .block (unready S.stage.kept S.engine T.code user run u0 u6 (L.quiet rfl rfl rfl))
      fun v ⟨run, same⟩ => ?_
    have S := S.move run same
    exact .block (nil_unready S.stage.kept T.code user canonical run) fun w there =>
      .done (S.leaves there)
  refine .block (skips S.stage.kept S.engine T.code user run u0 u2 u6 ⟨small.1.2, small.2⟩ L.marked
    taproot) fun v ⟨run, ⟨v0, v2, v6⟩, same⟩ => ?_
  replace S := S.move run same
  replace rich : H.charge 24 + H.charge 24 ≤ H.room v.mem := same ▸ rich
  by_cases anchor : n = 1 ∧ size = 2
  · obtain ⟨rfl, rfl⟩ := anchor
    exact S.compares T ⟨v0, v2, v6⟩ (by omega) canonical rich
  exact .block (plain S.stage.kept S.engine T.code user run v0 v6 ⟨small.1.2, small.2⟩ anchor)
    fun w ⟨run, w0, same⟩ => (S.move run same).accepts T w0 (by omega) canonical (same ▸ rich)

end BtcLean.Impl.ISA.X86.WitnessStart
