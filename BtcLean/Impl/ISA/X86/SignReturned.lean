import BtcLean.Impl.ISA.X86.SignCaller
import BtcLean.Impl.ISA.X86.SignInputs
import BtcLean.Impl.ISA.X86.TapPathReturned

/-!
  # What the signature hash reads if the caller passes the hashes on x86-64

  The caller of NewEngine passes the cached hashes of the transaction and a fetcher for the spent
  outputs. NewEngine asks the fetcher only for the output of the signed input, so the table has
  one entry.

  Checked claims:
  * The hashes and this entry are what the signature hash of Taproot reads.
-/

namespace BtcLean.Impl.ISA.X86.WitnessTap

open BtcLean.Impl.Btcd.RiscV (Word Memory)
open BtcLean.Impl.ISA.Loop
open BtcLean.Impl.ISA.Multisig (Item Seen)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.Tokenizer (word)
open BtcLean.Impl.ISA.X86.NewEngine
open BtcLean.Script (SpendContext)

variable {p : Permissions} {live I : Word → Prop} {respond : State → Option State} {H : GoHeap}
  {a : StackArea} {room : Nat} {m : Memory} {r : Nat → Word} {f : Flags}
  {old fs ra n rows row itab obj method out wit vm pair main alt q : Word} {items : List Item}
  {wcap most : Nat} {key : List UInt8} {i count : Nat}
  {at_ : Spend.Entry (UserSpan p.readable) m old (r 7) (r 6) i count ([] : List UInt8).length}
  {flags : Script.Flags} {ctx : SpendContext} {s : State} {sc : Word}

/-- The hashes of the caller and the entry that NewEngine made. -/
theorem SignCaller.signs
    (h : SignCaller p live I respond H a room m r f old fs ra n rows row itab obj method out wit
      items wcap most key at_ flags ctx sc)
    (ret : ReturnedFetched p live respond old fs vm pair main alt r f m at_.script at_.cap
      (nativeWords r 1 key.length) n row obj method out q s) :
    SignInputs p (withCell r q I) s.mem ctx (r 10) (q, n) most := by
  obtain ⟨built, entry, table, even⟩ := fetched_done ret
  have seen : ∀ x, Seen p I x → Seen p (withCell r q I) x ∧ s.mem x = m x :=
    fun x mem => ⟨⟨mem.1, .inl mem.2⟩, (h.rested built).same x mem.2⟩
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
  obtain ⟨o, own, prev⟩ := h.output
  refine ⟨h.cached.kept seen, h.spent, ⟨inside, h.look.few.trans (by decide)⟩, even, ?_, o,
    index ▸ own, ?_⟩ <;> rw [← place]
  · have part := table.field (8 * ctx.index) 8 (by omega)
    exact ⟨place ▸ part.1, fun j lt => ⟨place ▸ part.2 j lt, .inr (hits_offset (i := j) lt)⟩⟩
  rw [entry]
  exact prev.kept seen

end BtcLean.Impl.ISA.X86.WitnessTap
