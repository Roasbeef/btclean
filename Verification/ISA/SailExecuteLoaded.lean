import SailExecuteLayout

/-!
  # The adjacent Execute and loop text under restricted fetch

  The linker laid these two symbols back to back. Treating them
  together lets the halfword certificate check both sides of the
  boundary. The same table of images applies before construction,
  between allocation requests and at Execute entry.

  Checked claims:
  * Each wrapper and loop fetch stays within the certified image.
  * Retaining the caller's live bytes keeps every image mapped.
-/

namespace BtcLean.Impl.ISA.RV64.SailCheck

open BtcLean.Impl.Btcd.RiscV
open BtcLean.Impl.ISA.SpendImages BtcLean.Impl.ISA.TokenizerImages

set_option maxRecDepth 65536

open NewEngine (Setup StackSetup ParserImage ParseInput ObjectRuntime StackRuntime
  ViaObject ObjectCall ViaPair StackCall ViaStack ViaStacks Objects StackAllocations
  Returned Clear StackClear Transaction child child_top)
open Execute (Images DispatchStack invoke PushAfter PushItems PushControl)
open BtcLean.Impl.ISA.Tokenizer (word)

variable {p : Permissions} {live : Word → Prop} {m heap : Memory} {r : Nat → Word}
  {old vm pair main alt script cap ra data a g len capacity : Word}
  {respond : State → Option State} {s t : State} {code : Array (BitVec 8)}
  {bytes : List UInt8} {tokens : List Script.Token} {n i : Nat}

/-- Two adjacent mapped symbols form one executable image, with the
original byte order at every offset. -/
theorem combined {head addr : Word} {left right : Array (BitVec 8)}
    (adjacent : head.toNat + left.size = addr.toNat)
    (first : TextAccess p head left.size) (second : TextAccess p addr right.size)
    (lo : Text.Mapped head left m) (hi : Text.Mapped addr right m) :
    TextAccess p head (left ++ right).size ∧ Text.Mapped head (left ++ right) m := by
  have next : head + BitVec.ofNat 64 left.size = addr := by
    apply BitVec.eq_of_toNat_eq
    rw [BitVec.toNat_add, BitVec.toNat_ofNat]
    omega
  have offset (i : Nat) (h : left.size ≤ i) :
      addr + BitVec.ofNat 64 (i - left.size) = head + BitVec.ofNat 64 i := by
    rw [← next, BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_of_le h]
  constructor
  · rw [Array.size_append]
    refine ⟨first.1, by have := second.2.1; omega, ?_⟩
    intro i ok
    by_cases h : i < left.size
    · exact first.2.2 i h
    rw [← offset i (by omega)]
    exact second.2.2 _ (by omega)
  intro i ok
  rw [getElem!_pos (left ++ right) i ok]
  rw [Array.size_append] at ok
  by_cases h : i < left.size
  · rw [Array.getElem_append_left h, lo i h, getElem!_pos left i h]
  rw [Array.getElem_append_right (by omega), ← offset i (by omega),
    hi _ (by omega), getElem!_pos right _ (by omega)]

private theorem joined (images : Images p live old m) :
    TextAccess p btcdRV64ExecuteBase executeText.size ∧
    Text.Mapped btcdRV64ExecuteBase executeText m :=
  combined (by decide +kernel) images.wrapper.2.1 images.loop.2.1 images.wrapper.1 images.loop.1

/-- Restriction permits both separate symbols of the combined image
and the Step symbol which has a distinct image. -/
theorem execute_images (h : Images p live old m) : Images (executeOnly p) live old m := by
  have all := (member_access (images := ExecuteImages) .wrapper (joined h).1).2
  refine ⟨⟨h.wrapper.1, ⟨h.wrapper.2.1.1, ?_⟩, h.wrapper.2.2⟩,
    ⟨h.loop.1, ⟨h.loop.2.1.1, ?_⟩, h.loop.2.2⟩, execute_member .method h.method⟩
  · simpa using all.field 0 btcdRV64Execute.size (by decide +kernel)
  exact all.field 80 btcdRV64ExecuteLoop.size (by decide +kernel)

/-- All certified images are executable and mapped after any run
preserving the constructor caller's live bytes outside its frame. -/
theorem execute_loaded (env : Setup p live old m) (support : StackSetup p live old m)
    (image : ParserImage p live m old g) (images : Images p live old m)
    (op : NewEngine.Loaded live old m btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode
      (TextAccess p btcdRV64ExecuteOpcodeBase btcdRV64ExecuteOpcode.size))
    (dispatch : NewEngine.Loaded live old m btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode
      (TextAccess p btcdRV64DispatchOpcodeBase btcdRV64DispatchOpcode.size))
    (keep : Core.Heap.Preserved live old 296 m heap) : Loaded p ExecuteImages heap := by
  intro a code member
  have load {b : Word} {text : Array (BitVec 8)}
      (h : NewEngine.Loaded live old m b text (TextAccess p b text.size))
      (mem : ExecuteImages b text) : TextAccess p b text.size ∧ Text.Mapped b text heap ∧
        ∃ fuel, everyHalfword text 0 fuel = true :=
    ⟨h.2.1, (h.after keep).1, execute_fetches mem⟩
  cases member
  · have ex := joined (p := p) (old := old) (live := live)
      ⟨images.wrapper.after keep, images.loop.after keep, images.method.after keep⟩
    exact ⟨ex.1, ex.2, execute_fetches .wrapper⟩
  · exact load images.method .method
  · exact load image.next .token
  · exact load op .opcode
  · exact load dispatch .dispatch
  · exact load env.engine .constructor
  · exact load image.parser .parser
  · exact load env.jump .newJump
  · exact load env.allocator .object
  · exact load support.jump .sliceJump
  · exact load support.allocator .slice

#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.combined
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_images
#assert_axioms BtcLean.Impl.ISA.RV64.SailCheck.execute_loaded

end BtcLean.Impl.ISA.RV64.SailCheck
