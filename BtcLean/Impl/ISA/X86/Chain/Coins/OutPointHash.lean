import BtcLean.Impl.ISA.RV64.Chain.Coins.OutPointHash
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.Closing
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.Start
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.WordOne
import BtcLean.Impl.ISA.X86.Chain.Coins.OutPointHash.WordTwo

/-!
# The hash code of an outpoint in Core on x86-64

`SipHashUint256Extra` is SipHash-2-4 of the 32 bytes of a hash and four more bytes. The hash
table of a coin cache uses it with the number of the output and a secret key.

Checked claims:

* `leads_outPointHash`: the function returns SipHash-2-4 of the outpoint.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain (StateIn outPointHash spells_words)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {fs : Word} {m : Memory} {r : Nat → Word} {f : Flags}
  {o : OutPoint} {s : SipHash.State}

/-- The compiler has removed a term that occurs twice. -/
private theorem four_terms (d f b t e : Word) : d ^^^ f ^^^ b ^^^ t = e ^^^ (b ^^^ f) ^^^ t ^^^
    (d ^^^ e) := by
  rw [show e ^^^ (b ^^^ f) ^^^ t ^^^ (d ^^^ e) = d ^^^ f ^^^ b ^^^ t ^^^ (e ^^^ e) by ac_rfl,
    BitVec.xor_self, BitVec.xor_zero]

set_option maxRecDepth 65536 in
/-- The last round and the sum. -/
private theorem hashEnd (host : Host p lib fs) (site : HashSite p r o m) {t : State}
    (now : Turning p fs r m 802#64 [6, 2, 1, 0] s [] t) :
    Leads p lib t (Returned saved ⟨coreAMD64OutPointHashBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)]
      fun q _ => q 0 = s.round.sum) := by
  obtain ⟨_, u, g, heap, seg⟩ := t
  obtain ⟨at_, tls, u4, kept, df, ⟨v0, v1, v2, v3⟩, -, code, changes, sg⟩ := now
  dsimp only at at_ tls u4 kept df v0 v1 v2 v3 code changes sg
  subst at_
  obtain rfl := tls.symm
  have ⟨link, _, stack, top, shown, bytes, vout, apart⟩ := site
  have ⟨guard, guardFixed, keep, _, _⟩ := host
  have code' := code .outPointHash
  x_run code'
  x_run code'
  have sum : (s.v3.rotateLeft 16 ^^^ s.v2 + s.v3).rotateLeft 21 ^^^
      (s.v1.rotateLeft 13 ^^^ s.v0 + s.v1) + (s.v2 + s.v3) ^^^
      (s.v1.rotateLeft 13 ^^^ s.v0 + s.v1).rotateLeft 17 ^^^
      ((s.v1.rotateLeft 13 ^^^ s.v0 + s.v1) + (s.v2 + s.v3)).rotateLeft 32 = s.round.sum := by
    simp only [SipHash.State.sum, SipHash.State.round]
    rw [BitVec.add_comm (s.v2 + s.v3)]
    exact four_terms _ _ _ _ _
  rw [sum]
  x_return

/-- `SipHashUint256Extra` returns the hash code of the outpoint. -/
theorem leads_outPointHash (host : Host p lib fs) (code : Linked p CoreCoinsAMD64.image m)
    (site : HashSite p r o m) :
    Leads p lib ⟨coreAMD64OutPointHashBase, r, f, m, fs⟩
      (Returned saved ⟨coreAMD64OutPointHashBase, r, f, m, fs⟩ [(r 4 - 24#64, 24)] fun q _ =>
        q 0 = outPointHash (r 7) (r 6) o) := by
  have all := (outPointStart (f := f) host code site).bind fun _ now => (hashTwo host site now).bind
    fun _ now => (hashThree host site now).bind fun _ now => (hashFour host site now).bind
    fun _ now => (hashFive host site now).bind fun _ now => (hashSix host site now).bind
    fun _ now => (hashSeven host site now).bind fun _ now => (hashEight host site now).bind
    fun _ now => (hashNine host site now).bind fun _ now => (hashTen host site now).bind
    fun _ now => (hashEleven host site now).bind fun _ now => (hashTwelve host site now).bind
    fun _ now => (hashThirteen host site now).bind fun _ now => hashEnd (f := f) host site now
  rw [outPointHash, spells_words site.bytes]
  exact all

end BtcLean.Impl.ISA.X86.Chain
