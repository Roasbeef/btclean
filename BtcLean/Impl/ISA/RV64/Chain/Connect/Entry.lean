import BtcLean.Impl.ISA.BlockImages.CoreBlockRV64
import BtcLean.Impl.ISA.BlockImages.CoreCoinsRV64
import BtcLean.Impl.ISA.BlockImages.CoreConnectRV64
import BtcLean.Impl.ISA.BlockImages.CoreHeaderRV64
import BtcLean.Impl.ISA.BlockImages.CoreHeightsRV64
import BtcLean.Impl.ISA.BlockImages.CoreLinksRV64
import BtcLean.Impl.ISA.RV64.Chain.CheckHeader.Code
import BtcLean.Impl.ISA.RV64.Chain.Connect.Places
import BtcLean.Impl.ISA.RV64.Chain.Host

/-!
# What `ConnectBlock` stores at its start

Checked claims:

* `ConnectEntry.copied`: the frame survives a step that keeps these parts of the stack.
-/

namespace BtcLean.Impl.ISA.RV64.Chain

open BtcLean.Impl.Btcd.RiscV (Word Memory readLE)
open BtcLean.Impl.ISA.Symbolic BtcLean.Impl.ISA.BlockImages
open Wide

variable {p : Permissions} {lib : Library} {r : Nat → Word} {cell : Word} {mid heap : Memory}

/-- The parts of the frame with the arguments and with the saved registers. -/
def entryFixed (r : Nat → Word) : List (Word × Nat) :=
  [(r 2 - 3096#64, 8), (r 2 - 3056#64, 16), (r 2 - 2920#64, 8), (r 2 - 120#64, 120)]

/-- The saved registers, the guard and the arguments. -/
structure ConnectEntry (p : Permissions) (lib : Library) (cell : Word) (r : Nat → Word)
    (heap : Memory) : Prop where
  /-- The return address. -/
  s1 : readLE heap (r 2 - 8#64) 8 = r 1
  /-- The caller's register 8. -/
  s8 : readLE heap (r 2 - 16#64) 8 = r 8
  /-- The caller's register 9. -/
  s9 : readLE heap (r 2 - 24#64) 8 = r 9
  /-- The caller's register 18. -/
  s18 : readLE heap (r 2 - 32#64) 8 = r 18
  /-- The caller's register 19. -/
  s19 : readLE heap (r 2 - 40#64) 8 = r 19
  /-- The caller's register 20. -/
  s20 : readLE heap (r 2 - 48#64) 8 = r 20
  /-- The caller's register 21. -/
  s21 : readLE heap (r 2 - 56#64) 8 = r 21
  /-- The caller's register 22. -/
  s22 : readLE heap (r 2 - 64#64) 8 = r 22
  /-- The caller's register 23. -/
  s23 : readLE heap (r 2 - 72#64) 8 = r 23
  /-- The caller's register 24. -/
  s24 : readLE heap (r 2 - 80#64) 8 = r 24
  /-- The caller's register 25. -/
  s25 : readLE heap (r 2 - 88#64) 8 = r 25
  /-- The caller's register 26. -/
  s26 : readLE heap (r 2 - 96#64) 8 = r 26
  /-- The caller's register 27. -/
  s27 : readLE heap (r 2 - 104#64) 8 = r 27
  /-- The copy of the guard. -/
  sg : readLE heap (r 2 - 120#64) 8 = readLE heap cell 8
  /-- The chain state object. -/
  object : readLE heap (r 2 - 3096#64) 8 = r 10
  /-- The option to check the block only. -/
  just : readLE heap (r 2 - 3056#64) 8 = r 15
  /-- The state for the verdict. -/
  state : readLE heap (r 2 - 3048#64) 8 = r 12
  /-- The entry of the block in the index. -/
  index : readLE heap (r 2 - 2920#64) 8 = r 13
  /-- The guard and the library. -/
  host : Host p lib cell heap
  /-- The code of the function. -/
  code : Linked p CoreConnectRV64.image heap
  /-- The code of the coin cache. -/
  coins : Linked p CoreCoinsRV64.image heap
  /-- The code of the block checks. -/
  headerCode : HeaderCode p heap
  /-- The code of the small functions for the start and the end. -/
  links : Linked p CoreLinksRV64.image heap
  /-- The code of the vector of heights. -/
  grows : Linked p CoreHeightsRV64.image heap

/-- The code of the block checks. -/
theorem ConnectEntry.blocks (h : ConnectEntry p lib cell r heap) :
    Linked p CoreBlockRV64.image heap := h.headerCode.text

/-- The code of the block index. -/
theorem ConnectEntry.headers (h : ConnectEntry p lib cell r heap) :
    Linked p CoreHeaderRV64.image heap := h.headerCode.header

/-- The frame survives a step that keeps these parts of the stack. -/
theorem ConnectEntry.copied (h : ConnectEntry p lib cell r mid) (same : Frozen p mid heap)
    (frame : ∀ q ∈ entryFixed r, Copy mid heap q.1 q.1 q.2) : ConnectEntry p lib cell r heap := by
  have guard := fixed_copy same h.host.guardFixed
  simp only [entryFixed, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true,
    and_true] at frame
  obtain ⟨one, two, three, four⟩ := frame
  obtain ⟨s1, s8, s9, s18, s19, s20, s21, s22, s23, s24, s25, s26, s27, sg, object, just, state,
    index, host, code, coins, headerCode, links, grows⟩ := h
  have host := host.frozen same
  have code := code.frozen same
  have coins := coins.frozen same
  have headerCode := headerCode.frozen same
  have links := links.frozen same
  have grows := grows.frozen same
  constructor <;> rv_fact

end BtcLean.Impl.ISA.RV64.Chain
