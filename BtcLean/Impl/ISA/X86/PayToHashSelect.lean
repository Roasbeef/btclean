import BtcLean.Impl.ISA.X86.PayToHashChange
import BtcLean.Impl.ISA.X86.PayToHashThird

/-!
  # The redeem script as the third script on x86-64

  Checked claims:
  * The engine can run any script whose bytes are inputs.
  * The saved copy of the stack gives Step the redeem script.
  * After the locking script the loop runs the redeem script, or Execute returns
    the error for a false top item.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.Execute (scriptCount ScriptIndex)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (OutsideTables word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.PayToHash.Tail (area_apart here layout links second_run Redeem refused_run
  switchCost third_run)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {k : Site}
  {c : Cursor} {t : State} {v : View} {first m : Memory} {cost d fee n : Nat}
  {old g vm pair main data data' cap room : Word} {depth : Nat} {xs ys : List (List UInt8)}
  {bytes script : List UInt8} {bit : Bool}

/-- The engine can run a script among its inputs. -/
theorem select_script (w : World p H J m old g vm pair main depth)
    (other : ParseInput p (Around J old) m old g data cap bytes) (image : Image p J m)
    (read : Span p.readable data' script.length) (span : Span J data' script.length)
    (stored : Stored data' script m) (fits : script.length ≤ room.toNat ∧ room.toNat < 2 ^ 63)
    (valid : Spend.Parses script) : ParseInput p (Around J old) m old g data' room script := by
  have away : DisjointRead (base old - word 168) 568 data' script.length :=
    area_apart (a := loopArea old depth) ⟨span.1, fun i hi => w.frame.off _ (span.2 i hi)⟩
      (by have := w.deep; dsimp only; omega) (by dsimp only; decide)
  have at_ (x : Word) (off : Nat) (eq : base old - word 168 + word off = x) (n : Nat)
      (le : off + n ≤ 568) : DisjointRead x n data' script.length :=
    eq ▸ away.storeField off n le
  have access := other.access
  have move {x : Word} {n : Nat} (h : OutsideTables x n data bytes.length btcdAMD64Slot
      btcdAMD64OpcodesBase btcdAMD64SuccessBase) (off : Nat)
      (eq : base old - word 168 + word off = x) (le : off + n ≤ 568) :
      OutsideTables x n data' script.length btcdAMD64Slot btcdAMD64OpcodesBase
        btcdAMD64SuccessBase := ⟨at_ x off eq n le, h.2⟩
  exact
    { access :=
        { layout := access.layout
          guard := access.guard
          guardFrame := access.guardFrame
          guardSpill := access.guardSpill
          tables := move access.tables 40 (by simp only [base, word]; bv_omega) (by decide)
          spill := move access.spill 32 (by simp only [base, word]; bv_omega) (by decide)
          separate := access.separate
          barrier := access.barrier
          flag := access.flag
          flagSpill := access.flagSpill
          lookup := fun i hi => (image.opcodes.lookup image.user read script[i]).1
          recordRW := access.recordRW
          recordGuard := access.recordGuard
          recordTables :=
            move access.recordTables 0 (by simp only [base, word]; bv_omega) (by decide)
          recordFlag := access.recordFlag }
      outside := move other.outside 272 (by simp only [base, child, word]; bv_omega) (by decide)
      backing := span.mono fun _ => .inl
      contents := stored
      fits := fits.1
      limit := fits.2
      valid := valid }

/-- The saved stack with the redeem script on top. -/
theorem Stands.redeem (s : Stands p H I first k c xs (ys ++ [script]) v cost J m)
    (w : World p H J m k.old k.g k.vm k.pair k.main k.depth)
    (other : ParseInput p (Around J k.old) m k.old k.g data cap bytes) (image : Image p J m)
    (small : script.length < 2 ^ 31) (valid : Spend.Parses script) :
    ∃ ptr room, Redeem p H ⟨base k.old, k.depth, layout.top⟩ m k.vm k.main v.saved.1 ptr room
        ys.length script ∧ Span J ptr script.length ∧
      ParseInput p (Around J k.old) m k.old k.g ptr room script := by
  obtain ⟨ptr, room, header, fits, read, span, stored⟩ := s.kept.top
  have copy := s.copy
  rw [List.length_append, List.length_singleton] at copy
  exact ⟨ptr, room,
    { copy := .input w.frame copy.1 copy.2
      engine := moved_clear (owned_input w.engine copy.2)
      table := owned_input w.items copy.2
      header := header
      script := .input w.frame read span
      apart := moved_clear (owned_input w.engine span)
      stored := stored
      small := small
      room := fits }, span, select_script w other image read span stored fits valid⟩

/-- Execute returned. -/
theorem _root_.BtcLean.Impl.ISA.X86.Runs.final {g : Word}
    (h : Runs k.ra (base k.old + word 312) g t)
    (r0 : t.regs 0 = if bit then 0 else btcdAMD64ErrorITabBase) : Final k bit t :=
  ⟨h.pc, h.stack.trans (by simp only [base, word]; bv_omega), r0⟩

/-- The end of the locking script. -/
theorem second_change (g : Gone p H I first k c (ys ++ [Bool.item bit]) (ys ++ [script]) v cost t)
    (image : Image p I first) (calls : Calls p lib H d fee) (steady : Steady lib)
    (guard : Span I (k.g + 16) 8) (deep : 320 + d ≤ k.depth) (canonical : k.ra.toNat < 2 ^ 47)
    (index : c.index = 1) (done : c.pos = c.bytes.length) (bound : c.bytes.length < 2 ^ 31)
    (few : 0 < ys.length ∧ ys.length < 999) (limit : v.limit = word 2)
    (clean : v.flags.getLsbD 5 = false)
    (saved : v.saved.2 = (word (ys.length + 1), word (ys.length + 1)))
    (list : Span p.readable v.list 48 ∧ Span I v.list 48)
    (small : 0 < script.length ∧ script.length < 2 ^ 31) (valid : Spend.Parses script)
    (heap : cost + switchCost H ≤ H.room first) :
    Served p lib (fun u => (bit = false ∧ Final k false u) ∨ bit = true ∧ ∃ data room new,
      Here p H I first k ⟨data, room, 2, script, 0, ys.length, 0, 0⟩ ys (ys ++ [script])
        { v with list := new, limit := 4, separator := 0 } (cost + switchCost H) u) t := by
  obtain ⟨J, passed, s⟩ := g
  have now := s.moved.image passed.world guard image
  have room' := s.moved.grown.room
  have size : c.items = ys.length + 1 := by simpa using s.on.1
  have w := passed.world
  have e := passed.known s.fixed (by omega)
  obtain ⟨run, r0⟩ := passed.runs
  have input : Span J v.list 48 := list.2.mono s.moved.more
  obtain ⟨n, len⟩ : ∃ n, ys.length = n + 1 := ⟨ys.length - 1, by omega⟩
  obtain ⟨ptr, room, item, own⟩ := s.on.2.top.item w.frame w.engine w.items w.apart (by omega)
  obtain ⟨data, cap, r, span, next⟩ := s.redeem w passed.script now small.2 valid
  refine ((second_run now calls passed.frames e deep run r0 (i := c.bytes.length)
    ⟨rfl, by rw [← done]; rfl⟩ index ⟨by simp [View.at, index, scriptCount], limit⟩ clean rfl
    (.input w.frame list.1 input) (moved_clear (owned_input w.engine input))
    (size.trans (by rw [len]))
    (by omega) (by rw [← len]; exact item) (moved_clear (owned_input w.engine own))
    (Prod.ext rfl saved) (by omega) r (List.length_pos_iff.mp small.1) valid w.engine
    (by omega)).fsBase steady).bind fun u ⟨post, seg⟩ => ?_
  change Served p lib _ u
  rcases post with ⟨no, run, tag, b⟩ | ⟨yes, run, new, b, e, ⟨fresh, even⟩, header, copied⟩
  · refine .block (refused_run now b.rebase.kept canonical run tag) fun q ⟨at_, _, r0⟩ => ?_
    exact .done (.inl ⟨no, at_.final r0⟩)
  obtain ⟨moved, start⟩ := land (c' := ⟨data, cap, 2, script, 0, ys.length, 0, 0⟩) w b e fresh run
    (seg.trans passed.step.entry.2.2.2.1) next
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, by simp [scriptCount], by rw [len]⟩, ⟨rfl, rfl, rfl⟩,
      by simp [ScriptIndex], small.1, rfl, rfl, rfl⟩
  refine .block start fun q ⟨ready, since⟩ => .done (.inr ⟨yes, data, cap, new, _, ready, ?_⟩)
  have slots : Stack p (With J new 96) k.main ys u.mem :=
    s.kept.left.copied moved.more moved.same fun i lt => copied i lt
  have own : Span (With J new 96) new 96 := With.span fresh.read.1
  refine Stands.along (m := u.mem) (xs := ys) (c := ⟨data, cap, 2, script, 0, ys.length, 0, 0⟩)
    (extra := 0) ⟨⟨rfl, slots⟩, ?_, ⟨s.copy.1, s.copy.2.mono moved.more⟩,
      s.kept.after moved.more moved.same (moved.words s.copy.2), s.moved.trans moved,
      span.mono moved.more, fun _ => ⟨⟨fresh.read.field 48 24 (by decide),
        own.field 48 24 (by decide)⟩, ?_, header⟩⟩ ⟨rfl, ?_⟩ since.trail ⟨rfl, rfl, rfl, rfl⟩
  · exact fun q mem => e.fields q (fixed_sub _ rfl rfl q mem)
  · have := fresh.read.1
    dsimp only
    bv_omega
  · exact slots.after (fun _ h => h) since.frame.same fun off n fits => since.slots off n (by omega)

/-- The end of the redeem script. -/
theorem third_change {olds : List (List UInt8)}
    (g : Gone p H I first k c (ys ++ [Bool.item bit]) olds v cost t)
    (image : Image p I first) (calls : Calls p lib H d fee)
    (guard : Span I (k.g + 16) 8) (deep : 128 + d ≤ k.depth) (canonical : k.ra.toNat < 2 ^ 47)
    (index : c.index = 2) (done : c.pos = c.bytes.length) (bound : c.bytes.length < 2 ^ 31)
    (few : ys.length < 1000) (clean : v.flags.getLsbD 5 = false)
    (heap : cost + H.charge 24 + H.charge 24 ≤ H.room first) :
    Served p lib (Final k bit) t := by
  obtain ⟨J, passed, s⟩ := g
  have now := s.moved.image passed.world guard image
  have room' := s.moved.grown.room
  have size : c.items = ys.length + 1 := by simpa using s.on.1
  have w := passed.world
  obtain ⟨run, r0⟩ := passed.runs
  obtain ⟨ptr, room, item, own⟩ := s.on.2.top.item w.frame w.engine w.items w.apart (by omega)
  exact (third_run now calls passed.frames (passed.known s.fixed (by omega)) canonical deep run r0
    (i := c.bytes.length) ⟨rfl, by rw [← done]; rfl⟩ index
    (by simp [View.at, index, scriptCount, word]) clean rfl size few item
    (moved_clear (owned_input w.engine own))
    (by omega)).mono fun _ ⟨at_, _, r0⟩ => at_.final r0

end BtcLean.Impl.ISA.X86.PayToHash
