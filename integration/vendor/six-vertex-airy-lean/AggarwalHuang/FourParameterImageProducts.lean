import AggarwalHuang.FourParameterJacobian

namespace AggarwalHuang
open Set
noncomputable section

theorem image_fourParameterMap (Q₁ Q₂ Q₃ Q₄ : ℝ → ℝ) (S₁ S₂ S₃ S₄ : Set ℝ) :
    fourParameterMap Q₁ Q₂ Q₃ Q₄ '' ((S₁ ×ˢ S₂) ×ˢ (S₃ ×ˢ S₄))=
      ((Q₁ '' S₁) ×ˢ (Q₂ '' S₂)) ×ˢ ((Q₃ '' S₃) ×ˢ (Q₄ '' S₄)) := by
  ext p
  constructor
  · rintro ⟨q,hq,rfl⟩
    exact ⟨⟨⟨q.1.1,hq.1.1,rfl⟩,⟨q.1.2,hq.1.2,rfl⟩⟩,
      ⟨⟨q.2.1,hq.2.1,rfl⟩,⟨q.2.2,hq.2.2,rfl⟩⟩⟩
  · rintro ⟨⟨⟨a,ha,hea⟩,⟨b,hb,heb⟩⟩,⟨⟨c,hc,hec⟩,⟨d,hd,hed⟩⟩⟩
    exact ⟨((a,b),(c,d)),⟨⟨ha,hb⟩,⟨hc,hd⟩⟩,
      Prod.ext (Prod.ext hea heb) (Prod.ext hec hed)⟩

end
end AggarwalHuang
