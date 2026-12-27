import BtcLean.Impl.ISA.RV64.WideServices

/-!
  # Two sets of permissions on the wide RV64 machine

  The program may write some bytes, and its runtime may also write its own records. No one
  writes to any other byte, so the code and the constants stay in memory.

  Checked claims:
  * `Leads.kept`: if the program and the library write only bytes that the second set of
    permissions lets them write, then the whole run changes no other byte.
-/

namespace BtcLean.Impl.ISA.RV64

open BtcLean.Impl.Btcd.RiscV (Word Memory State)

/-- Under `q` the program may run and read the same bytes as under `p`, or fewer, and it may
write the same bytes or more. -/
structure Permissions.Looser (p q : Permissions) : Prop where
  /-- The bytes that can run. -/
  run : ∀ x, q.executable x → p.executable x
  /-- The bytes that can be read. -/
  read : ∀ x, q.readable x → p.readable x
  /-- The bytes that can be written. -/
  write : ∀ x, p.writable x → q.writable x

namespace Wide

variable {p q : Permissions} {lib : Library} {post : State → Prop} {s : State} {m heap : Memory}

/-- What does not change under fewer rights also does not change under more. -/
theorem Frozen.looser (h : Frozen p m heap) (loose : p.Looser q) : Frozen q m heap :=
  fun x no => h x fun write => no (loose.write x write)

/-- A run keeps the bytes that neither the program nor the library may write. -/
theorem Leads.kept (h : Leads p lib s post) (loose : p.Looser q) (keep : Contained q lib) :
    Leads p lib s fun t => post t ∧ Frozen q s.mem t.mem :=
  h (fun s => Leads p lib s fun t => post t ∧ Frozen q s.mem t.mem)
    (fun _ h => .done ⟨h, .refl⟩)
    (fun _ _ path h => Served.code path
      (h.mono fun _ k => ⟨k.1, ((Trace.frozen path).looser loose).trans k.2⟩))
    fun _ ready some h => .call ready some fun t reply =>
      (h t reply).mono fun _ k => ⟨k.1, (keep _ _ ready reply).trans k.2⟩

end Wide

end BtcLean.Impl.ISA.RV64
