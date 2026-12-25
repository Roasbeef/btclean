import BtcLean.Impl.ISA.X86.PayToHashSecond

/-!
  # Step starts the redeem script on x86-64

  Checked claims:
  * Step parses the redeem script and appends it to the list of scripts. Then it
    restores the saved stack without this script.
-/

namespace BtcLean.Impl.ISA.X86.PayToHash.Tail

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE DisjointRead)
open BtcLean.Impl.ISA.RV64 (Permissions Span)
open BtcLean.Impl.ISA.RV64.Deletion (Stored)
open BtcLean.Impl.ISA.RV64.NewEngine (SliceAt)
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages
open BtcLean.Impl.ISA.Tokenizer (word)

set_option maxRecDepth 32768

variable {p : Permissions} {lib : Library} {H : GoHeap}
  {sp g vm main bp ra data room old : Word} {depth d fee n cost k : Nat} {I : Word → Prop}
  {start first : Memory} {s : State} {v : View} {rs : List (Word × Nat)} {bytes : List UInt8}

/-- The saved stack with the redeem script on top. -/
structure Redeem (p : Permissions) (H : GoHeap) (a : StackArea) (m : Memory)
    (vm main old data room : Word) (n : Nat) (bytes : List UInt8) : Prop where
  /-- The copies of the headers. -/
  copy : Source p H a m old (24 * (n + 1))
  /-- They lie outside the engine. -/
  engine : DisjointRead vm 440 old (24 * (n + 1))
  /-- They lie outside the array of the main stack. -/
  table : DisjointRead main (24 * 1003) old (24 * (n + 1))
  /-- The header of the redeem script. -/
  header : SliceAt m (old + word (24 * n)) data (word bytes.length) room
  /-- The bytes of the redeem script can be read. -/
  script : Source p H a m data bytes.length
  /-- They lie outside the engine. -/
  apart : DisjointRead vm 440 data bytes.length
  /-- The redeem script. -/
  stored : Stored data bytes m
  /-- Its size. -/
  small : 0 < bytes.length ∧ bytes.length < 2 ^ 31
  /-- The size is at most the capacity. -/
  room : bytes.length ≤ room.toNat ∧ room.toNat < 2 ^ 63
  /-- It consists of complete opcodes. -/
  valid : Spend.Parses bytes

/-- The redeem script parses, and Step asks for a longer list. -/
theorem parse_step (image : Image p I start)
    (b : Stage p H layout [(vm, 440)] sp g depth I start first (links sp vm bp ra) 0 s.mem)
    (e : Engine p H ⟨sp, depth, layout.top⟩ I s.mem vm main (v.fields main))
    (deep : 280 ≤ depth) (run : Runs (here + 655) sp g s) (r0 : s.regs 0 = 0)
    (list : v.count = word 2 ∧ v.limit = word 2)
    (saved : v.saved = (old, word (n + 1), word (n + 1))) (few : n < 1000)
    (r : Redeem p H ⟨sp, depth, layout.top⟩ s.mem vm main old data room n bytes) :
    CheckedArrives p s fun u => ∃ m,
      Stage p H layout [(vm, 440)] sp g depth I start first
        (redeemed data (word bytes.length) room (links sp vm bp ra)) 0 m ∧
      Engine p H ⟨sp, depth, layout.top⟩ I m vm main (v.fields main) ∧
      Enters btcdAMD64GrowSliceBase (here + 811) sp g m u ∧ u.regs 0 = v.list ∧
        (u.regs 3 = word 3 ∧ u.regs 1 = word 2 ∧ u.regs 7 = 1) ∧
        u.regs 6 = GoElement.bytes.base := by
  have user := image.user
  have code := image.code (here, btcdAMD64EngineStep) (by simp [texts])
  have parser := image.code (btcdAMD64CheckScriptParsesBase, btcdAMD64CheckScriptParses)
    (by simp [texts])
  have next := image.code (btcdAMD64NextBase, btcdAMD64Next) (by simp [texts])
  have inner : 8 + 272 ≤ depth := by omega
  have tall : 40 ≤ 8 + layout.top := by decide
  refine arrives_bind (fetch b.rebase e code user (by omega) run r0 (n := n)
    ⟨by rw [saved], by rw [saved]⟩ (by omega) (part_source r.copy (24 * n) 24 (by omega))
    r.header) fun t ⟨m, c, e, at_, t0, t3, t1, t7⟩ => ?_
  have away := (c.far r.script (.single r.apart)).1
  have within := (c.turn (c.kept.entered at_ (by omega))).string r.script (.single r.apart)
    r.stored
  refine arrives_bind (parse_run (at_.enter c.kept.frame parser inner tall (by decide)) next parser
    user image.opcodes le_rfl t0 t1 r.small.2 (by rw [t7]; exact r.room)
    (t3 ▸ c.kept.passes at_ inner tall away) (t3 ▸ within) r.valid)
    fun u ⟨back, u0, effect⟩ => ?_
  have k := c.kept.called at_ (by omega) effect (of_decide_eq_true rfl) (by decide)
  refine arrives_mono (extend ((b.join c).turn k) (e.kept k) code user (by omega) (at_.back back) u0
    list) fun w ⟨m, b, e, at_, rest⟩ => ⟨m, b, e, at_, rest⟩

end BtcLean.Impl.ISA.X86.PayToHash.Tail
