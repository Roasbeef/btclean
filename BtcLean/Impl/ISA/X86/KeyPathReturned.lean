import BtcLean.Impl.ISA.X86.KeyPathCaller
import BtcLean.Impl.ISA.X86.KeyPathOpened
import BtcLean.Impl.ISA.X86.TapPathReturned

/-!
  # The engine that NewEngine returns for a key spend on x86-64

  Checked claims:
  * This engine holds the key spend: the program, the witness, the cached hashes
    and the table with the spent output.
-/

namespace BtcLean.Impl.ISA.X86.WitnessKeyPath

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (taken)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Impl.ISA.X86.WitnessTap (TapOpened cell_eq fetched_done withCell)
open BtcLean.Script (SpendContext)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {room : Nat} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit vm pair main alt q : Word} {items : List Item}
  {wcap most : Nat} {key sig : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {ctx : SpendContext} {s : State}

/-- The returned engine holds the key spend. -/
theorem KeyCaller.given
    (h : KeyCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit
      items wcap most key sig at_ flags ctx)
    (ret : ReturnedFetched p live respond old fs vm pair main alt r f m at_.script at_.cap
      (nativeWords r 1 key.length) n row obj method out q s)
    (opened : TapOpened p ctx flags vm (r 0 + 2) (r 1 + -2) wit key items wcap
      (taken vm pair (withCell r q I)) s.mem)
    (same : ∀ x, I x → taken vm pair (withCell r q I) x ∧ s.mem x = m x) :
    KeyGiven p vm ctx (r 0 + 2) wit key sig items wcap most (taken vm pair (withCell r q I))
      s.mem := by
  obtain ⟨done, entry, table, even⟩ := fetched_done ret
  have seen : ∀ x, Seen p I x → Seen p (taken vm pair (withCell r q I)) x ∧ s.mem x = m x :=
    fun x mem => ⟨⟨mem.1, (same x mem.2).1⟩, (same x mem.2).2⟩
  have index := h.body.2
  have small : ctx.index < 2 ^ 60 := by
    have one := h.look.inside
    have two := h.look.few
    have three := at_.valid
    have four := at_.fits
    rw [at_.index, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at one
    omega
  have inside : ctx.index < n.toNat := by
    have one := h.look.inside
    rwa [at_.index, index, word, BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)] at one
  have place : cell r q = q + word (8 * ctx.index) :=
    cell_eq (at_.index.trans (congrArg word index))
  have outs := done.outputs
  obtain ⟨o, own, prev⟩ := h.output
  refine key_given (cap := r 1 + -2) (count := n) (prevs := q) (at_ := out) (out := o) opened.spend
    opened.input opened.names h.program opened.large h.shape h.present.2 h.lengths.1 h.lengths.2
    ?_ ?_ ⟨outs.1, outs.2.1⟩ ⟨inside, h.look.few.trans (by decide)⟩ even ?_ (place ▸ entry)
    (prev.kept seen) (index ▸ own)
  · rw [done.cached.1]
    exact h.cached.kept seen
  · rw [h.spent, opened.spend.body, Spend.TxRead.body_inputs, BitVec.add_assoc]
    rfl
  · rw [← place]
    have part := table.field (8 * ctx.index) 8 (by omega)
    exact ⟨place ▸ part.1, fun j lt => ⟨place ▸ part.2 j lt, .inl (.inr (hits_offset
      (i := j) lt))⟩⟩

end BtcLean.Impl.ISA.X86.WitnessKeyPath
