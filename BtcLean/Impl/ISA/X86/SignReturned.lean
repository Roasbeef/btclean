import BtcLean.Impl.ISA.LoopTapBase
import BtcLean.Impl.ISA.X86.SignCaller
import BtcLean.Impl.ISA.X86.TapPathReturned

/-!
  # The arguments of the signature hash in the returned engine on x86-64

  The engine refers to the transaction, to the cached hashes and to the table of the spent
  outputs. The signature hash of Taproot gets its arguments from there.

  Checked claims:
  * The arguments are valid for every hash type.
  * The opcodes of a tapscript get all their inputs from the engine that NewEngine returns.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Taproot (engineArgs given_all)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.Loop (taken)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script (SpendContext)
open BtcLean.Script.Taproot (annex?)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {room : Nat} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit vm pair main alt q : Word} {items : List Item}
  {wcap most : Nat} {key : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {ctx : SpendContext} {s : State}

/-- The arguments of the signature hash for every hash type. -/
theorem SignCaller.args
    (h : SignCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit
      items wcap most key at_ flags ctx)
    (ret : ReturnedFetched p live respond old fs vm pair main alt r f m at_.script at_.cap
      (nativeWords r 1 key.length) n row obj method out q s)
    (opened : TapOpened p ctx flags vm (r 0 + 2) (r 1 + -2) wit key items wcap
      (taken vm pair (withCell r q I)) s.mem)
    (same : ∀ x, I x → taken vm pair (withCell r q I) x ∧ s.mem x = m x) (kind : UInt8) :
    Taproot.Given p (taken vm pair (withCell r q I)) s.mem (engineArgs s.mem vm kind) kind ctx.index
      ctx.spentOutputs most := by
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
  have at16 : vm + 8 + 8 = vm + 16 := by rw [BitVec.add_assoc]; rfl
  have outs := done.outputs
  dsimp only at outs
  have spend := opened.spend
  obtain ⟨o, own, prev⟩ := h.output
  have cached := h.cached.kept seen
  rw [← done.cached.1] at cached
  have all := given_all (tx := vm + 8) (at_ := out) (count := n) (prevs := q) kind spend.tx
    spend.lined spend.sized (by rw [at16]; exact spend.index.2)
    (by rw [h.spent, spend.body, Spend.TxRead.body_inputs])
    (spend.body ▸ cached) ⟨inside, h.look.few.trans (by decide)⟩ even ?_ (place ▸ entry)
    (prev.kept seen) (index ▸ own)
  · rw [← spend.index.1] at all
    unfold engineArgs
    rw [outs.1, outs.2.1]
    exact all
  · rw [← place]
    have part := table.field (8 * ctx.index) 8 (by omega)
    exact ⟨place ▸ part.1, fun j lt => ⟨place ▸ part.2 j lt, .inl (.inr (hits_offset
      (i := j) lt))⟩⟩

/-- What the opcodes of a tapscript read from the returned engine. -/
theorem SignCaller.base
    (h : SignCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit
      items wcap most key at_ flags ctx)
    (ret : ReturnedFetched p live respond old fs vm pair main alt r f m at_.script at_.cap
      (nativeWords r 1 key.length) n row obj method out q s)
    (opened : TapOpened p ctx flags vm (r 0 + 2) (r 1 + -2) wit key items wcap
      (taken vm pair (withCell r q I)) s.mem)
    (same : ∀ x, I x → taken vm pair (withCell r q I) x ∧ s.mem x = m x) (large : 520 ≤ most) :
    TapBase p (taken vm pair (withCell r q I)) s.mem vm ctx
      (annex? (items.map Item.bytes).reverse) most where
  fixed := opened.fixed
  cache := opened.spend.cache
  tx := opened.spend.tx
  body := opened.spend.body
  long := h.annex
  items := large
  given := fun _ _ kind _ _ => h.args ret opened same kind

end BtcLean.Impl.ISA.X86.WitnessTap
