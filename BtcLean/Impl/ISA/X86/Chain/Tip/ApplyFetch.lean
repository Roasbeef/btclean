import BtcLean.Impl.ISA.X86.Chain.Tip.ApplyRead

/-!
  # Core's `ConnectTip` on x86-64 gets the block of the entry

  Checked claims:
  * `leads_applyFetch`: the program has a block, from the caller or from a file.
-/

namespace BtcLean.Impl.ISA.X86.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.RV64 (Permissions)
open BtcLean.Impl.ISA.RV64.Chain hiding callStack CallReady ApplyCalls TipRun TipState TipReady
  TipTurns TipDoes
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {H : Heap (UserData p)} {C : TipRest H}
  {B : List TipBlock → TipRest H} {K : ChainPlace} {T : TipPlace}
  {fits : List Word → Word → Prop} {lang fs x y d e : Word} {c k z : Nat}
  {m0 m mid : Memory} {r u : Nat → Word} {g : Flags} {V : ChainView}
  {R ts : List (Word × Nat)} {post : State → Prop}

/-- The program has a block of the entry `e`, from the caller or from a file. -/
theorem leads_applyFetch
    (entry : ApplyEntry p lib H C B K T fits lang fs c m0 r m k z V R ts x y d e)
    (state : ApplyState p lib H C K T fs r m V R ts ⟨k, true, z⟩ 0#64 0#64 ts
      ⟨V.active, none, none, []⟩ V (applyParts r) c mid)
    (kept : ApplyEarly K T r e u mid) (u4 : u 4 = r 4 - 1480#64)
    (next : HeldNext p lib H C K T fs c r m k z V R ts e post) :
    Leads p lib ⟨coreAMD64ConnectTipBase + 105#64, u, g, mid, fs⟩ post := by
  by_cases empty : x = 0#64
  · refine leads_applyNew entry state kept u4 empty
      fun q g heap a q4 q0 kept own live nonzero away state => ?_
    refine leads_applyFill entry state kept q4 q0 own live nonzero away
      fun q g heap q4 q7 q6 q2 kept back state live blank => ?_
    exact leads_applyRead entry state kept q4 q7 q6 q2 back live blank next
  · exact leads_applyCached entry state kept u4 empty next

end BtcLean.Impl.ISA.X86.Chain
