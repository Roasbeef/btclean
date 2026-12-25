import BtcLean.Impl.ISA.X86.PayToHashEnter
import BtcLean.Impl.ISA.X86.PayToHashFirst
import BtcLean.Impl.ISA.X86.PayToHashStands

/-!
  # From the unlocking script to the locking script of a P2SH spend on x86-64

  Checked claims:
  * After a change of the script the loop stands at the first opcode of the next
    one.
  * After the unlocking script it runs the locking script. It saves a copy of
    the stack for the redeem script.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Execute (scriptCount ScriptIndex)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Execute
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.PayToHash.Tail (here layout links held_links close_run save_run)

variable {p : Permissions} {lib : Library} {H : GoHeap} {I J : Word → Prop} {k : Site}
  {c c' : Cursor} {t u : State} {v v' : View} {first m : Memory} {cost n d fee : Nat}
  {rs : List (Word × Nat)} {o data room : Word} {xs old : List (List UInt8)}
  {bytes : List UInt8}

/-- The loop starts the script that Step selected. The object that Step
allocated is an input from now on. -/
theorem land (w : World p H J m k.old k.g k.vm k.pair k.main k.depth)
    (b : Stage p H layout rs (base k.old) k.g k.depth J m m (links (base k.old) k.vm k.bp k.ra)
      cost u.mem)
    (e : Engine p H ⟨base k.old, k.depth, layout.top⟩ J u.mem k.vm k.main (v'.fields k.main))
    (new : New p H o n m u.mem) (run : Runs (here + 1765) (base k.old) k.g u)
    (seg : u.fsBase = k.fs)
    (script : ParseInput p (Around J k.old) m k.old k.g c'.data c'.cap c'.bytes)
    (fresh : Fresh v' c') :
    Moved p H J (With J o n) cost m u.mem ∧
      CheckedArrives p u fun t =>
        Ready p H (With J o n) k c' t ∧ Since p H (With J o n) k 0 1003 u.mem t.mem := by
  have moved := b.moved
  obtain ⟨world, scripts⟩ := moved.world w script
  have more : ∀ x, J x → With J o n x := fun _ => .inl
  have all := world.adopt (new.owned w.frame) (w.engine.miss new.free).flip
    (w.items.miss new.free).flip (scripts script)
  exact ⟨⟨more, moved.same, moved.grown, moved.cached⟩,
    start_script all (script_mono (scripts script) more) run seg b.kept.holds e fresh⟩

/-- The end of the unlocking script. -/
theorem first_change (g : Gone p H I first k c xs [] v cost t) (image : Image p I first)
    (calls : Calls p lib H d fee) (steady : Steady lib) (guard : Span I (k.g + 16) 8)
    (deep : 128 + d ≤ k.depth) (index : c.index = 0) (done : c.pos = c.bytes.length)
    (bound : c.bytes.length < 2 ^ 31) (few : xs.length ≤ 1000)
    (list : Span p.readable v.list 48 ∧ Span I v.list 48)
    (header : RV64.NewEngine.SliceAt first (v.list + word (24 * 1)) data (word bytes.length) room)
    (script : ParseInput p (Around I k.old) first k.old k.g data room bytes)
    (text : Span I data bytes.length)
    (some' : 0 < bytes.length ∧ bytes.length < 2 ^ 31)
    (heap : cost + H.charge 24 + H.charge (24 * xs.length) ≤ H.room first) :
    Served p lib (fun u => ∃ copy, Here p H I first k ⟨data, room, 1, bytes, 0, xs.length, 0, 0⟩
      xs xs { v with saved := (copy, word xs.length, word xs.length), separator := 0 }
      (cost + (H.charge 24 + H.charge (24 * xs.length))) u) t := by
  obtain ⟨J, passed, s⟩ := g
  have now := s.moved.image passed.world guard image
  have room' := s.moved.grown.room
  have size := s.on.1
  have w := passed.world
  have e := passed.known s.fixed (by omega)
  have b : Stage p H layout (movedWords k.vm) (base k.old) k.g k.depth J t.mem t.mem
      (links (base k.old) k.vm k.bp k.ra) 0 t.mem := ⟨passed.frames, .refl⟩
  obtain ⟨run, r0⟩ := passed.runs
  have input : Span J v.list 48 := list.2.mono s.moved.more
  have items : c.items ≤ 1000 := size.trans_le few
  refine ((close_run held_links now calls b e (fun _ mem => mem) deep run r0 items
      (n := c.bytes.length)
    ⟨rfl, by rw [← done]; rfl⟩ (by omega)).fsBase steady).bind fun u1 ⟨⟨run1, b1, e1⟩, seg1⟩ => ?_
  change Served p lib _ u1
  have head : RV64.NewEngine.SliceAt t.mem (v.list + word (24 * 1)) data (word bytes.length) room :=
    (s.moved.words list.2).header (by decide) header
  refine ((save_run now calls b1 e1 deep run1 items index (by simp [View.at, index, scriptCount])
    (.input w.frame list.1 input) head (moved_clear (owned_input w.engine input)) ?_
    (.owned w.items) w.engine ?_).fsBase steady).bind fun u2
    ⟨⟨run2, copy, b2, e2, new, copied⟩, seg2⟩ => ?_
  · intro bad
    have := congrArg BitVec.toNat bad
    rw [word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at this
    exact some'.1.ne' this
  · rw [Nat.zero_add]
    change H.charge 24 + H.charge (24 * c.items) ≤ H.room t.mem
    rw [size]
    omega
  change Served p lib _ u2
  obtain ⟨moved, start⟩ := land (c' := ⟨data, room, 1, bytes, 0, xs.length, 0, 0⟩) w b2 e2 new run2
    (seg2.trans (seg1.trans passed.step.entry.2.2.2.1)) (s.moved.script script)
    ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, by simp [View.at, index, scriptCount], size⟩,
      ⟨rfl, rfl, rfl⟩, .inr rfl, some'.1, rfl, rfl, rfl⟩
  refine .block start fun u ⟨ready, since⟩ => .done ⟨copy, _, ready, ?_⟩
  change New p H copy (24 * c.items) t.mem u2.mem at new
  change ∀ x, x < c.items → Copied u2.mem t.mem copy k.main x at copied
  have total : cost + (H.charge 24 + H.charge (24 * xs.length)) =
      cost + (0 + H.charge 24 + H.charge (24 * c.items)) + 0 := by rw [size]; omega
  rw [total]
  have span : Span (With J copy (24 * c.items)) copy (24 * xs.length) := by
    rw [← size]
    exact With.span new.read.1
  have slots : Same u2.mem t.mem k.main (24 * xs.length) := fun off n fits =>
    (b2.far (.owned w.items) (moved_clear w.apart.flip)).2 off n (by omega)
  refine Stands.along (m := u2.mem) (xs := xs) (c := ⟨data, room, 1, bytes, 0, xs.length, 0, 0⟩)
    ⟨?_, ?_, ?_, ?_, s.moved.trans moved,
      text.mono fun x mem => moved.more x (s.moved.more x mem), ?_⟩
    ⟨rfl, ?_⟩ since.trail ⟨rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, s.on.2.after moved.more moved.same slots⟩
  · intro q mem
    rw [← size] at mem
    exact e2.fields q (fixed_sub _ rfl rfl q mem)
  · exact ⟨by rw [← size]; exact new.read, span⟩
  · exact s.on.2.copied moved.more moved.same fun i lt => copied i (by omega)
  · exact fun bad => absurd bad (show (1 : Word) ≠ 2 by decide)
  · exact (s.on.2.after moved.more moved.same slots).after (fun _ h => h) since.frame.same
      fun off n fits => since.slots off n (by omega)

end BtcLean.Impl.ISA.X86.PayToHash
